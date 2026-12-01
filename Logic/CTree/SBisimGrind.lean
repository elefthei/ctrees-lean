/- SPDX-License-Identifier: MIT -/
module
-- Lean-only module, no Rocq counterpart.

public import CTree

/-!
# `grind` up to strong bisimulation

`grind` closes goals up to `=` only. Its preprocessor rewrites every `t ~ u` (`sbisim Eq`) to the
equality `sbq t = sbq u` of strong-bisimilarity classes, so `~` hypotheses, goals and instances
of `~` lemmas enter the congruence closure: reflexivity, symmetry and transitivity of `~` are free,
and `=` rewrites of the trees inside compose with them. `sbisim` is never a pattern symbol, so
`@[grind .]` on a `~` lemma triggers on `sbq` of its left-hand tree (plain `@[grind]` also prints
its pattern choice). `>>=` is a congruence in its first argument (`sbq_bind_eq`), and
guards vanish (`sb_guard`).

`grind` never rewrites under a binder: in `(t >>= fun _ => pure r) >>= k`, reassociation strands
`pure r >>= k` under `fun _`. Equations that answer `r` after a prefix `t` therefore state it as
`Functor.mapConst r t`, and `mapConst_bind` puts `k r` where the congruence closure sees it.
-/

@[expose] public section
universe u v

namespace Tisl
open CTree CTree.FixedPoint
open Event (Effect)

variable {E C : Effect.{u}} {X Y : Type (max u v)}

/-- Strong bisimilarity `~` as a setoid. -/
def sbisimSetoid (E C : Effect.{u}) (X : Type (max u v)) : Setoid (CTree.{u,v} E C X) :=
  ⟨sbisim Eq, sbisim_equivalence ⟨fun _ => rfl, .symm, .trans⟩⟩

/-- The strong-bisimilarity class of a tree. -/
def sbq (t : CTree.{u,v} E C X) : Quotient (sbisimSetoid.{u,v} E C X) := Quotient.mk _ t

@[grind norm] theorem sbisim_iff_sbq {t u : CTree.{u,v} E C X} : t ~ u ↔ sbq t = sbq u :=
  ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩

attribute [grind symbol 0] sbisim

/-- `>>=` on classes, through its first argument. -/
def sbq_bind (q : Quotient (sbisimSetoid.{u,v} E C X)) (k : X → CTree.{u,v} E C Y) :
    Quotient (sbisimSetoid.{u,v} E C Y) :=
  Quotient.lift (fun t => sbq (t >>= k))
    (fun _ _ h => sbisim_iff_sbq.1 (sbisim_clo_bind_eq h fun _ => sbisim_refl _)) q

@[grind =] theorem sbq_bind_eq (t : CTree.{u,v} E C X) (k : X → CTree.{u,v} E C Y) :
    sbq (t >>= k) = sbq_bind (sbq t) k := rfl

attribute [grind .] sb_guard
attribute [grind =] stuck_bind translate_ret translate_stuck

@[grind =] theorem mapConst_bind {Z : Type (max u v)} (x : X) (t : CTree.{u,v} E C Y)
    (k : X → CTree.{u,v} E C Z) :
    (Functor.mapConst x t >>= k) = (t >>= fun _ => k x) := by
  rw [show Functor.mapConst x t = t >>= fun _ => pure x from map_eq_bind_pure _ _, bind_assoc]
  simp only [pure_bind']

end Tisl
