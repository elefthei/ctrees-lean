/- SPDX-License-Identifier: MIT -/
module

import CTree

namespace Test
open CTree CTree.CTree
open Event (Effect)

variable {E B : Effect.{0}} {R : Type}

/-! Structural computation and guarded loop turns. -/

example (k : Nat → CTree E B Nat) : ((.stuck : CTree E B Nat) >>= k) = .stuck := by simp

example : (CTree.step (pure 1) >>= fun x => pure (x + 1) : CTree E B Nat) = .step (pure 2) := by
  simp

private def d {I A : Type} (j : I) (e : E.I) (_ : I) : CTree E B (I ⊕ A) :=
  .vis e fun _ => .guard (.ret (.inl j))

example {I A : Type} (j : I) (e : E.I) :
    observe (.iter j (d (A := A) (B := B) j e)) =
      .vis e fun _ => .guard (.guard (.iter j (d j e))) := rfl

example {I S : Type} (i : I) (s : I → CTree E B (I ⊕ R)) (k : R → CTree E B S) :
    (iter i s >>= k) = .iter i fun j => s j >>= bindK k := rfl

example {S T : Type} (t : CTree E B R) (k : R → CTree E B S) (h : S → CTree E B T) :
    (t >>= k) >>= h = t >>= fun x => k x >>= h := CTree.bind_assoc _ _ _

/-! The tower tactics operate on Mathlib fixed points. -/

section Tower
open CTree.FixedPoint

def constB (p : Prop) : Rel Nat Nat →o Rel Nat Nat := OrderHom.const _ fun _ _ => p

example (x y : Nat) : OrderHom.gfp (constB True) x y := by
  coinduction _ _ _
  trivial

example (x y : Nat) : ¬ OrderHom.gfp (constB False) x y := fun h => gfp_pfp (b := constB False) _ _ h

example (b : Rel Nat Nat →o Rel Nat Nat) (R : Rel Nat Nat) (hR : Chain b R)
    (x y : Nat) (h : b R x y) : R x y := by step; exact h

end Tower

/-! Loop presentations, behavioural equality and strong transitions. -/

example : (spin : CTree E B Nat) ≠ .guard spin := nofun
example : (spin : CTree E B Nat).observe = (guard spin).observe := rfl
example : (spin : CTree E B Nat) ~ (.guard spin : CTree E B Nat) := sbisim_spin_unfold
example : ¬ (spin : CTree E B Nat) ~ (spinS : CTree E B Nat) :=
  fun h => spinS_not_isStuck (isStuck_sbisim (sbisim_symm h) spin_isStuck)
example {I : Type} (i : I) (s : I → CTree E B (I ⊕ Nat)) :
    (iter i s).observe = (s i >>= iterK s).observe := observe_iter i s

example (p : CTree E B Nat)
    (step : CTree E B Nat → CTree.{0,1} E B (CTree E B Nat ⊕ PUnit.{2})) :
    (CTree.iter p step : CTree.{0,1} E B PUnit.{2}).observe = (step p >>= iterK step).observe :=
  observe_iter p step

example (t : CTree E B Nat) :
    (CTree.lift t : CTree.{0,1} E B (ULift Nat)).observe = CTreeF.map ULift.up CTree.lift t.observe :=
  observe_lift t

example (t u : CTree E B02 Nat) : trans .tau (CTree.brS2 t u) u := trans_brS2_r

example : trans (.val 2) ((pure 1 : CTree E B Nat) >>= fun x => pure (x + 1)) .stuck :=
  trans_bind_r (trans_ret 1) (trans_ret 2)

example : isStuck (CTree.spin : CTree E B Nat) := spin_isStuck

example (l : Label E) (u : CTree E B Nat) (h : trans l (pure 3) u) : l = .val 3 :=
  (trans_ret_inv h).2

/-! Strong bisimulation. -/

example : (CTree.guard (pure 1) : CTree E B Nat) ~ (pure 1 : CTree E B Nat) := sb_guard _

example (t u : CTree E B R) (k : R → CTree E B Nat) (h : t ~ u) :
    (t >>= k) ~ (u >>= k) := sbisim_clo_bind_eq h fun _ => sbisim_refl _

example {I : Type} (i : I) (s : I → CTree E B (I ⊕ Nat)) :
    iter i s ~ s i >>= iterK s := sbisim_iter_unfold

-- A body that always restarts the outer loop distinguishes flattening from dropping that loop.
example :
    let k : PUnit → CTree E B (PUnit ⊕ (PUnit ⊕ Nat)) := fun _ => .ret (.inr (.inl ⟨⟩))
    ¬ (iter ⟨⟩ fun j => iter j k) ~ iter ⟨⟩ k := by
  intro k h
  have loops : (iter ⟨⟩ fun j => iter j k) ~ (spin : CTree E B Nat) :=
    sbisim_iter_codiagonal k ⟨⟩
  have silent := isStuck_sbisim loops spin_isStuck
  have returns : trans (.val (Sum.inl PUnit.unit : PUnit ⊕ Nat)) (iter ⟨⟩ k) .stuck := Trans_.val
  obtain ⟨l, u, hu, _, _⟩ := (sbisim_unfold.1 h).2 _ _ returns
  exact silent l u hu

example (c : B.I) : (spin : CTree E B Nat) ~ (spin_gen c : CTree E B Nat) :=
  sbisim_unfold.2 (isStuck_sb spin_isStuck (spin_gen_isStuck _))

example (t u : CTree E B2 R) : CTree.br2 t u ~ .br2 u t := br2_commut t u

end Test
