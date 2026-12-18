# Porting notes

This port covers the choice-tree theory and the eleven example files in
[vellvm/ctrees](https://github.com/vellvm/ctrees). Paths in the layout table are relative to
Rocq's `theories/`; the [examples table](#examples) uses `examples/`.

The indexed effects, subeffects and event handlers come from the Rocq library
[DeepSpec/InteractionTrees](https://github.com/DeepSpec/InteractionTrees).
Choice trees use inductive syntax; the project does not build an interaction-tree coalgebra.

## Layout

| Rocq | Lean |
|---|---|
| `Core/{Utils,Index,CTreeDefinitions}.v` | `CTree/Core/{Utils,Index,Definitions}.lean` |
| `coinduction` library | dependency [coinduction4lean](https://github.com/rogerburtonpatel/coinduction4lean) (namespace `Coinduction`) |
| `Eq/{Equ,Shallow}.v` | Native `=` on syntax and observations in `CTree/Core/Definitions.lean` |
| `Eq/{Trans,SBisim}.v` | `CTree/Eq/{Trans,SBisim}.lean` (strong transitions and bisimulation) |
| `Eq/{SSim,Trace,Visible,IterFacts}.v` | `CTree/SSim/{SSim,Trace,Visible,IterFacts}.lean` |
| `Eq/{Epsilon,SSimAlt,SBisimAlt}.v` | `CTree/SSim/SBisimAlt.lean` (alternative bisimulation and its equivalence with `sbisim`) |
| `Misc/Head.v` | `CTree/Misc/Head.lean` (path-coded actions) |
| `Misc/Pure.v`, `Eq/Epsilon.v` | `CTree/Misc/Pure.lean` (simple handlers and deterministic silent returns) |
| `Interp/{Fold,FoldStateT}.v` | `CTree/Interp/{Fold,FoldStateT}.lean` (structural interpreters and congruence for simple handlers) |
| Removed | `Eq/{CSSim,WBisim}`, `Interp/{Internalize,Recursion,RecursionFacts,ITree}` |

## Conventions

- `CTree.{u,v} E B R` keeps events in `Type u`. Return values and loop states live in
  `Type (max u v)`; the syntax lives one universe higher. Thus a loop at `CTree.{0,1}` can
  store a `CTree.{0,0}` as its state. `iter i step` takes the state first; `trans.iter`
  inherits the transitions of one unfolded turn. `map` and `bind` are structural.
- The typeclass method follows Rocq's argument order: `MonadIter.iter body i` is
  definitionally `CTree.iter i body`. Its `StateT` instance threads the updated state
  through restarts and returns `(result, finalState)` on exit.
- `CTree.lift` moves a tree to a larger loop-state universe without changing its events or
  branches. Return values become `ULift`s; `head_lift` describes the change in one layer.
- Use `=` on tree constructors. For a finite derivation of the next non-loop node use
  `Exposes`; for executable schedulers use `head`. By `exposes_iff_head` these identify
  the same node, including its residual trees. Neither `trans` nor `Exposes` runs `head`.
- `ss L` is the forward simulation operator; `sbisim L := gfp (sb L)` checks both
  directions. `~` specialises it to equal labels and is scoped to `CTree`. The tactics are
  Rocq's: `coinduction R H`, `step`, `step at h`, `accumulate`, `tower induction`. Leave the
  arguments and hypotheses of the coinductive statement quantified in the goal
  (`∀ t u, P t u → t ~ u`). Chain elements are `R : Chain b`, applied through a coercion.
- Iteration guards back edges. `spinS`, `spinS_gen`, and `iterS` have a `guard` after each `step`
  on a back edge. Its observed head records that guard; `~` ignores it.
- Effects are `Event.Effect` (`I`, `O`); `Event.Handler E M` sends each `e : E.I` to `M (E.O e)`.
  Rocq's `-<` is `Event.Subeffect`. Lemmas that need every branch of an injected `br'` to be reachable also take
  `[LawfulSubeffect B₁ B]`; Rocq gets this for free.
- The port retains Rocq's top-level `sbisim` equational theory rather than a lemma-for-lemma
  translation: constructor congruences, guard laws, choice algebra, loop unfoldings, bind
  congruence for equal labels, and inversions.
- Rocq typeclass instances that only package lemmas (`Equivalence_*`, `PreOrder_*`, `Transitive_*`,
  `Reflexive_*`, `Proper` instances over `eq`) are theorems.

## Not ported

- Weak transitions and weak bisimulation. The Rocq Yield language imports weak bisimulation
  but does not use it.
- **Rocq-only tooling**: Ltac and tactic notations (`play`, `inv_trans`, `upto_bind`, `break`, …),
  printing-only notations, and `Arguments`/`Opaque`/`Typeclasses Opaque` directives.
- Chain-specialised duplicates of constructor rules and general label-update machinery for bind.

## Migration status

`CTree` exports structural `translate`, `interp`, and `interp_state`. For native high returns,
`interpL` and `interp_stateL` lift only the small handler responses. The state interpreter threads
native `(value, state)` pairs; its bind equation is syntactic equality and its loop unfolding
equates the observations. The generic fold and handler-refinement APIs were removed.
When applying `interp_state_unfold_iter` to a concrete sum type, Lean 4.36 can leave the
generic and specialized match expressions stuck. `set_option smartUnfolding false in` on the
consumer lets Lean compare their recursors without changing the statement.

Run `lake build` for all default targets, or `lake build Examples` for the ports below.

## Examples

| Rocq (`examples/`) | Lean (`Examples/`) |
|---|---|
| `AltBisim/BisimExample.v` | `AltBisim/BisimExample.lean` |
| `CCS/Syntax.v` | `CCS/Syntax.lean` |
| `CCS/Operational.v` | `CCS/Operational.lean` |
| `CCS/Denotation.v` | `CCS/Denotation.lean`, re-exporting `CCS/Denotation/{Pool,Para,Bang}.lean` |
| `CCS/OpDenot.v` | `CCS/OpDenot.lean` |
| `Coffee/coffeeCTree.v` | `Coffee/CoffeeCTree.lean` (capital `C`) |
| `ImpBr/ImpBr.v` | `ImpBr/ImpBr.lean` |
| `SimpleSim/SimExample.v` | `SimpleSim/SimExample.lean` |
| `Yield/Util.v` | `Yield/Util.lean` |
| `Yield/Par.v` | `Yield/Par.lean` |
| `Yield/Lang.v` | `Yield/Lang.lean` |

When comparing statements across the two ports:

1. Rocq's structural equivalence `≅` becomes `~` in example hypotheses and conclusions.
   CCS prefix and choice transitions keep the exact residual when it is a subterm.
2. A transition rule that constructs a composite target returns an actual residual `r` and
   proves `r ~ target`. The caller can invert the transition without assuming syntax equality.
3. There are no `Proper` instances for `equ` or lemmas solely for unfolding a cofixpoint up to
   `≅`. Use the explicit `~` unfolding lemmas, or `head_schedule` for the scheduler observation.
4. A `Proper` instance over a bisimulation approximant becomes a theorem with an explicit
   `R : Chain (sb Eq)` and a premise `R p p'` for each process argument.
5. Ltac, hints and printing notations are omitted. Use constructors instead of `↑`, `↓`, `!`,
   `⊕`, `0` and `⊢` where the Rocq notation clashes with Lean.
6. State transformers return `(value, state)`. `Fin.F1` and `Fin.FS i` are `0` and `i.succ`;
   `void1` is `Event.voidE`. At higher result universes, `.vis e fun _ ↦ t` sequences an event
   without requiring a higher-universe `trigger`.

CCS uses `ccsC = B2`. A tree cannot be its own loop state at the same universe, so `para` and
`bang` store paths into their original processes. `after` replays a path; `actionsAt` is the
port of Rocq's `Misc.Head` action view. Each parallel node makes a binary choice between the
left and right processes, with synchronization available when their actions are opposite.
`equiv_bisims` relates this implementation to the operational semantics of terms.

The Yield scheduler instead stores a pool of `CTree.{0,0}` threads and runs at `CTree.{0,1}`.
`Yield/Util.lean` uses `Fin n → α` for vectors and `Equiv.Perm (Fin n)` for permutations.
Removing a thread reindexes the remaining slots with `Fin.succAbove`.

Rocq's two pairs of trees in `AltBisim` become the same `iter` loops in Lean, so `t'` and `u'`
are not redeclared. `bisim_t_u` uses alternative bisimulation; `bisim_t'_u'_simple` proves the
same statement by iteration congruence.
