# ctrees-lean

Choice trees for nondeterministic and effectful programs in Lean 4, based on
[vellvm/ctrees](https://github.com/vellvm/ctrees). `CTree` is inductive syntax: `iter i step`
represents a loop, and `map` and `bind` recurse on the syntax. Executable schedulers use
`head` to inspect the next node. The labelled transition relation acts directly on syntax:
`iter i body` inherits each transition of `body i >>= iterK body`, with the same label and
residual. Unfolding the loop adds no `tau`.

Use Lean `=` for syntax. The judgment `Exposes t o` identifies the next non-loop constructor
and its exact children; `exposes_iff_head` connects it to the scheduler's computation.
Strong bisimulation (`~`) compares labelled transitions; it uses `OrderHom.gfp` from
`Mathlib.Order.FixedPoints`.

With Lean and Mathlib `v4.36.0`, the default build checks `Event`, `CTree`, all modules in
`Examples`, and `Test.CTree`. From a checkout:

```sh
lake exe cache get
lake build
```

The six directories under [`Examples/`](Examples/) correspond to the upstream examples:

- `AltBisim` and `SimpleSim`: two ways to prove bisimulation, and a one-way simulation.
- `Coffee`: vending machines with the same traces but different choices after a coin.
- `CCS`: operational and denotational semantics, and a proof that their bisimilarities agree.
- `ImpBr`: nondeterministic branching with mutable state.
- `Yield`: cooperative scheduling, invariant under permutations of the thread pool.

See the [file-by-file porting notes](PORTING.md#examples) for the corresponding Rocq sources.

## Install

For the earlier coinductive API, require the published release:

```toml
[[require]]
name = "ctrees"
git = "https://github.com/elefthei/ctrees-lean"
rev = "v0.1.2"
```

For the inductive API, pin the revision containing the migration instead of `v0.1.2`.

Reservoir listing (as `elefthei/ctrees`) is pending: Reservoir indexes repositories on its own and
has not picked this one up yet. Once it does, `scope = "elefthei"` can replace the `git` line.

`import Event` provides indexed effects, subeffects, and event handlers without importing trees.

## Equivalences

A `CTree E B X` returns values in `X`, performs events from `E`, and branches on choices from `B`.
A `br` node is a hidden choice; a `brS` node is a visible one that takes a step.

For example, `spin ≠ .guard spin`: their outer constructors differ. Their observations are
equal, however, so they have exactly the same transitions. `sbisim L` can compare trees with
different effect and return types using a label relation `L`. For equal labels,
`sbisim_clo_bind_eq` permits substitution of bisimilar trees and continuations.

Nested loops satisfy the codiagonal law up to `~` (`sbisim_iter_codiagonal`). To flatten a
body returning `I ⊕ (I ⊕ X)`, map both restart cases to `.inl` and the final result to `.inr`.

Nondeterministic choice satisfies the expected laws up to `~`:

```lean
import CTree
open CTree

variable {E : Event.Effect.{0}} {X : Type} (t u v : CTree E B2 X)

-- Hidden choice is associative, commutative and idempotent.
example : CTree.br2 (.br2 t u) v ~ .br2 t (.br2 u v) := br2_assoc t u v
example : CTree.br2 t u ~ .br2 u t := br2_commut t u
example : CTree.br2 t t ~ t := br2_idem t
-- Merging two equal visible branches leaves a visible step.
example : CTree.brS2 t t ~ .step t := brS2_idem t
```

## License

MIT ([LICENSE](LICENSE)), as is the Rocq original. The indexed effects adapted from
[coinductive-lean](https://github.com/ISTA-PLV/coinductive) retain their
[Apache-2.0 license](LICENSE-APACHE).
