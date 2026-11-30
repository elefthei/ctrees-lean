# Porting notes

How the Rocq sources map to Lean, the conventions that changed, and what was left out. The first
part covers [vellvm/ctrees](https://github.com/vellvm/ctrees) (`theories/`), the second
[vellvm/ticl](https://github.com/vellvm/ticl) (see [TISL](#tisl)).

`Coinductive/CoInd.lean` and `ITree/` come from
[coinductive-lean](https://github.com/ISTA-PLV/coinductive) @ `e9b076be`.
`ITree/Definition.lean` imports `Coinductive.CoInd` directly to keep the CCPO order separate from
Mathlib's order. `ITree/InterpM.lean` generalises the iteration classes to larger target monads.

## Layout

| Rocq | Lean |
|---|---|
| `Core/{Utils,Index,CTreeDefinitions}.v` | `CTree/Core/{Utils,Index,Definitions}.lean` |
| `coinduction` library (`tower.v`, `rel.v`) | `Coinductive/Tower.lean` (namespace `Coinduction`) |
| `Eq/{Equ,Shallow}.v` | `CTree/Eq/Equ.lean` |
| `Eq/{Trans,SBisim}.v` | `CTree/Eq/{Trans,SBisim}.lean` (strong transitions and bisimulation) |
| Removed | `Eq/{SSim,CSSim,Visible,Epsilon,SSimAlt,SBisimAlt,WBisim,Trace,IterFacts}`, `Misc/Pure`, `Interp/{Internalize,Recursion,RecursionFacts,ITree}` |

## Conventions

- `CTree.{u,v} E B R` keeps events in `Type u`. Return values and loop states live in
  `Type (max u v)`; the syntax lives one universe higher. Thus a loop at `CTree.{0,1}` can
  store a `CTree.{0,0}` as its state. `iter i step` takes the state first, and `observe` computes
  one layer. `map` and `bind` are structural; the monad laws hold for `=`.
- `CTree.lift` moves a tree to a larger loop-state universe without changing its events or
  branches. Return values become `ULift`s; `observe_lift` describes the change in one layer.
- `=` is syntactic. Rocq's `equ eq` is `≅` (`equ := OrderHom.gfp equF`). Use `equ_coind` or
  `equ_coind_upto` to compare observations. Loop unfoldings such as `iter_unfold` yield `≅`, not `=`.
- `sbisim L := OrderHom.gfp (sb L)`; `~` specialises it to equal labels. Both `≅` and `~` are
  scoped to `CTree`. Pous's tactics are `coinduction R hR CIH` and `step`; leave the arguments and
  hypotheses of the coinductive statement quantified in the goal (`∀ t u, P t u → t ~ u`).
- Iteration guards back edges. `spinS`, `spinS_gen`, and `iterS` have a `guard` after each `step`
  on a back edge. A guard is observable to `≅` but invisible to `~`.
- The classes in `ITree/InterpM.lean` and `CTree/Core/Utils.lean` accept `Type u → Type v`,
  including the tree monad `Type u → Type (u+1)`.
- Effects are `ITree.Effect` (`I`, `O`), and handlers `E ~> M` are `(e : E.I) → M (E.O e)`. Rocq's
  `-<` is `Subeffect`. Lemmas that need every branch of an injected `br'` to be reachable also take
  `[LawfulSubeffect B₁ B]`; Rocq gets this for free.
- The port retains Rocq's top-level `sbisim` equational theory rather than a lemma-for-lemma
  translation: constructor congruences, guard laws, choice algebra, loop unfoldings, bind
  congruence for equal labels, and inversions.
- Rocq typeclass instances that only package lemmas (`Equivalence_*`, `PreOrder_*`, `Transitive_*`,
  `Reflexive_*`, `Proper` instances over `eq`) are theorems.

## Not ported

- Weak transitions, weak bisimulation, traces, and the separate simulation theories.
- **Rocq-only tooling**: Ltac and tactic notations (`play`, `inv_trans`, `upto_bind`, `break`, …),
  printing-only notations, and `Arguments`/`Opaque`/`Typeclasses Opaque` directives.
- Chain-specialised duplicates of constructor rules and general label-update machinery for bind.

## Migration status

`CTree` exports structural `translate`, `interp`, and `interp_state`. For native high returns,
`interpL` and `interp_stateL` lift only the small handler responses. The state interpreter threads
native `(value, state)` pairs; its bind equation is syntactic equality and its loop unfolding is
structural equivalence (`≅`). The generic fold, head, and handler-refinement APIs were removed.
When applying `interp_state_unfold_iter` to a concrete sum type, Lean 4.36 can leave the
generic and specialized match expressions stuck. `set_option smartUnfolding false in` on the
consumer lets Lean compare their recursors without changing the statement.

`lake build Logic Test.Scheduler && lake build` checks the complete TICL port, the scheduler
regressions, and the default libraries. The scheduler-free subset can also be checked in Bash:

```sh
lake build Logic.Utils.{Utils,Relations,Lists,Maps,Vectors,Execution} \
  Logic.Sep.{Pcm,HeapModel} Logic.Events.{Writer,Heap,Yield} \
  Logic.{World,Kripke,Syntax,Semantics,Setoid,Congruence,Simulation} \
  Logic.CTree.{SBisimGrind,Core,Trace,Trans,CanStep,AX,AF,AG,EX,EF,EG,Ret,Bind,Sim,Heap,Iter,Soundness,TraceRules,State} \
  Logic.Yield.Scheduler Logic.Interp.{State,Refine,Heap}
```

The cooperative schedulers run low threads in `CTree.{0,1}`. Their worlds store native results;
event indices and answers remain small. A selection is a scheduler event: projection turns it into
one step, while instrumentation logs the selected slot. `Test/Scheduler.lean` checks the guards on
the actual successors as well as the decoded event sequences.

`Lang`, `Examples`, and `Test/Logic.lean` (which imports `Lang`) remain outside the default build.

## TISL

The following layout describes the port of [vellvm/ticl](https://github.com/vellvm/ticl)
(branch `lang/yield` @ `3235488`; `theories/` minus the old languages, and `examples/`).

- `Logic` (namespace `Tisl`; `Tisl.Yield` for schedulers, `Tisl.CSL`/`Tisl.Pcm`/`Tisl.Heap` for
  separation): the logic, its ctree model and structural rules, interpreters, the cooperative
  Yield/Fork scheduler stack, the CSL handler, the owned two-lineage machine and active separation.
- `Lang` (namespace `CoCSL`): the cooperative separation-logic language CoCSL.
- `Examples` (namespace `Examples.<path>`): every example under `examples/CSL/` plus `Tick`,
  `HiddenBr`, `IndexedSyntax` and `Scheduling`.

`Examples/CSL/Evidence.lean` records the 238 roots of `Evidence.v`. Their axiom checks are
outside the Phase 1 build.

### Layout

Paths are under `theories/` unless they start with `examples/`.

| Rocq | Lean |
|---|---|
| `Utils/{Utils,Relations,Lists,Maps,Vectors,Execution}.v` | `Logic/Utils/*.lean` (same names) |
| `Events/XE.v` + `CTree/Events/X.v` (Writer, Heap, Yield) | `Logic/Events/{Writer,Heap,Yield}.lean` |
| `Logic/{World,Kripke,Syntax,Semantics,Setoid,Congruence,Simulation}.v` | `Logic/*.lean` (same names) |
| `Utils/Pcm.v`, `Events/HeapModel.v` | `Logic/Sep/{Pcm,HeapModel}.lean` |
| `CTree/{Core,Events/State}.v`, `CTree/Trace.v` | `Logic/CTree/{Core,Trace}.lean` |
| `CTree/Logic/*.v` | `Logic/CTree/*.lean` (same names; `Trace.v` is `TraceRules.lean`) |
| `CTree/Interp/{State/Mod,Heap,Refine}.v` | `Logic/Interp/{State,Heap,Refine}.lean` |
| `CTree/Interp/Yield/*.v` | `Logic/Yield/*.lean` (same names) |
| `CTree/Interp/Yield/Mod.v` | `Logic/Yield/{Scheduler,Mod}.lean` |
| `CTree/Interp/Yield/SBisim.v` | `Logic/Yield/{SBisim,SBisimSchedule,SBisimAlign}.lean` |
| `CTree/Interp/CSL/{Mod,Frame}.v` | `Logic/Sep/{CSL,Frame}.lean` |
| `CTree/Interp/CSL/Owned.v` | `Logic/Sep/{Owned,OwnedProject,OwnedInterp}.lean` |
| `CTree/Interp/CSL/Asep.v` | `Logic/Sep/{AsepCore,Asep}.lean` |
| `Lang/CoCSL/Mod.v` | `Lang/CoCSL/{Syntax,Runners,RunnersFair,Early,Loops,KernelsNd,KernelsFair,Surface,Pools}.lean`, re-exported by `Lang/CoCSL/Mod.lean` |
| `Lang/CoCSL/{Sequential,Frame,Owned}.v` | `Lang/CoCSL/*.lean` (same names) |
| `Lang/CoCSL/Asep.v` | `Lang/CoCSL/{AsepModal,AsepSplit,Asep}.lean` |
| `examples/{Tick,HiddenBr,IndexedSyntax,Scheduling}.v` | `Examples/*.lean` (same names) |
| `examples/CSL/**/*.v` | `Examples/CSL/**/*.lean` (same names) |
| `examples/CSL/Allocator/Liveness.v` | `Examples/CSL/Allocator/{LivenessRanks,Liveness}.lean` |
| `examples/CSL/Frame/{Separation,Active}.v` | one file per Rocq `Module` under `Examples/CSL/Frame/{Separation,Active}/` |
| `examples/CSL/Frame/HeapObservations.v` | `Examples/CSL/Frame/HeapObservations/{Loops,Framed,Allocator}.lean` |

Rocq files that were too long for one Lean file are split by line range. Each piece imports the
previous one or is re-exported by a facade named after the Rocq file, and the pieces keep the Rocq
namespace, so Rocq paths such as `examples.CSL.Allocator.Liveness.allocator_agaf_fair` are unchanged.

### Conventions

These extend the ctrees conventions above.

- State pairs follow Lean's `StateT`: Rocq `(σ, x)` is `(x, σ)`, and formulas over `Σ * X` are over
  `X × Σ`.
- Formulas are `Ticl.{e,r} E i` with `i : Option (Type r)` (`TiclL E` for prefix formulas,
  `TiclR E X` for postconditions). `entails φ t w` is defined for every index. Notations are scoped in
  `Tisl.Notation`: `AX`, `AF`, `AG`, `AN`, `AU`, their `E` duals, `∧ₜ`, `∨ₜ`, `visWₜ`.
- The until modalities are the inductives `Auc`/`Euc`, inlined because Lean rejects the nested
  occurrence through `anc`; `auc_unfold` recovers the Rocq shape. `agc`/`egc` are `gfp`s.
- `Proper (sbisim eq ==> …)` hypotheses are `SbProper P`; `Proper` instances over `=` are dropped.
- `grind` works up to `~`: `Logic/CTree/SBisimGrind.lean` (Lean-only) rewrites `t ~ u` to the
  quotient equality `sbq t = sbq u`. The scheduler, thread and `sh` handler step laws carry
  `@[grind]` attributes, so the focused runner equations of `Logic/Sep/CSL.lean` and
  `Lang/CoCSL/Runners{,Fair}.lean` are `by grind`. `grind` cannot rewrite under binders: a
  continuation that must reduce inside `fun _ => …` still needs `simp`.
- Vectors are core `Vector` (`v[i]`, `v.set i x`, `Vector.cons`); `Fin.F1`/`Fin.FS i` are `0`/`i.succ`.
- `Logic` expresses program loops with `iter`. Detached language and example code still needs
  migration where it relies on `partial_fixpoint` or syntactic loop unfoldings.
- Prop-valued inductives are UpperCamel (`NotDone`, `ReclaimCredit`); theorem names are verbatim.
- Rocq `Let`s and section helpers that public statements mention are public `def`s.

### Not ported

- The older languages `Lang/{StImp,MeQ,MeS,HeapImp}.v` and their examples `Toy`, `Sec`, `Queue`,
  `Election` (and the `StoreExtension`/`HeapExtension` modules of `IndexedSyntax.v`).
- The 688-name ND×RR modality matrix of `Lang/CoCSL/Mod.v`: it is ported as two kernels polymorphic
  in the quantifier (ND runner and policy-generic runner, `KernelsNd`/`KernelsFair`), plus named
  ND/RR corollaries only for the 45 names other files use. Each kernel file's closing comment lists
  the names it covers.
- Ltac, tactic notations, hints and `vm_compute`; proofs use `decide`/`rfl`/`simp` and local
  macros instead. Per-file omissions are in a `-- Not ported:` comment at the end of each file.
