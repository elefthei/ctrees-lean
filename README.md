# ctrees-lean

Choice trees for nondeterministic and effectful programs in Lean 4, based on
[vellvm/ctrees](https://github.com/vellvm/ctrees). `CTree` is inductive syntax: `iter i step`
represents a loop, and `map` and `bind` recurse on the syntax. `observe` computes one layer,
putting a `guard` before each new loop turn.

Lean equality distinguishes loop presentations. Behavioural equality (`≅`) and strong bisimulation
(`~`) use `OrderHom.gfp` from `Mathlib.Order.FixedPoints`. `CTree.Eq.FixedPoint` provides
the proof rules and tactics for reasoning up to bisimulation.

The default build checks `Event`, `CTree`, `Logic`, `Lang`, all examples, and the
three `Test` modules with Lean and Mathlib `v4.36.0`. From a checkout:

```sh
lake exe cache get
lake build
```

`import Logic` includes all 63 [TICL](https://github.com/vellvm/ticl) modules: the cooperative
schedulers, their temporal and fairness proofs, and the owned heap semantics. `import Lang` adds the
CoCSL source language. See [migration status](PORTING.md#migration-status) for individual build targets.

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

`≅` compares observations constructor by constructor: `spin ≅ .guard spin`, although the two
terms are not equal. `~` compares labelled transitions and ignores guards. `sbisim L` can compare
trees with different effect and return types using a label relation `L`. For equal labels,
`sbisim_clo_bind_eq` permits substitution of both a bisimilar tree and pointwise bisimilar
continuations.

Nested loops satisfy the codiagonal law (`iter_codiagonal` for `≅`, `sbisim_iter_codiagonal`
for `~`). To flatten a body returning `I ⊕ (I ⊕ X)`, map both restart cases to `.inl` and the
final result to `.inr`. The flattened loop takes the same guards as the nested one.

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
