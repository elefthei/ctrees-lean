# Choice Trees in Lean 4

Choice trees are a cousin of interaction trees with built-in nondeterministic choice.
This is a Lean 4 port of the [Rocq library](https://github.com/vellvm/ctrees).
A `CTree E B X` can perform events from `E`, branch on choices from `B`, and return a value of type `X`.

## Meta

- Rocq library authors: Nicolas Chappe, Paul He, Ludovic Henrio, Eleftherios Ioannidis, Yannick Zakowski, and Steve Zdancewic.
- Indexed effects and coeffects: [DeepSpec/InteractionTrees](https://github.com/DeepSpec/InteractionTrees).
- License: [MIT](LICENSE).
- Lean and Mathlib version: `v4.36.0`.
- Imports: `import CTree` for choice trees; `import Event` for indexed effects, subeffects, and event handlers alone.

## Related papers

- [HAL preprint](https://hal.science/hal-05154458)
- [Earlier paper (ACM)](https://dl.acm.org/doi/10.1145/3571254)

## Building instructions

### Obtaining the project

```sh
git clone https://github.com/elefthei/ctrees-lean
cd ctrees-lean
```

### Installing dependencies and building

```sh
lake exe cache get
lake build
```

The default build checks `Event`, `CTree`, `Test.CTree`, and all six [ported examples](Examples/),
including the coffee machines, CCS, and the cooperative scheduler.

To use the inductive API in another Lake project, pin the `ctrees` Git dependency to a commit
that contains it. The published tag `v0.1.2` provides the earlier coinductive API.

## Changes from Rocq

Rocq defines choice trees coinductively. The Lean port uses inductive syntax with an explicit
loop constructor, `iter i body`, so `map` and `bind` recurse on the tree. A loop takes the
transitions of `body i >>= iterK body` with the same labels and residual trees. Unfolding
`iter` adds no `tau` step.

Lean's `=` compares syntax. For example, `spin ≠ .guard spin`, although the two trees have the
same labelled transitions. Schedulers use `head` to find the next non-loop constructor and its
children. In proofs, `Exposes t o` expresses that observation; `exposes_iff_head` connects the two.

Strong bisimulation (`~`) compares labelled transitions. It is a greatest fixed point from
[coinduction4lean](https://github.com/rogerburtonpatel/coinduction4lean), a port of
[Pous's coinduction library](https://github.com/damien-pous/coinduction) with its tactics
(`coinduction`, `step`, `accumulate`, `tower induction`, `symmetric`). For example, a hidden
choice between two copies of `t` satisfies `br2 t t ~ t`, while a visible choice retains a step:
`brS2 t t ~ step t`.

See the [porting notes](PORTING.md) for the correspondence between Rocq and Lean files.
