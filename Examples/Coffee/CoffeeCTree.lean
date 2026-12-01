/- SPDX-License-Identifier: MIT -/
module

public import CTree.SSim.Trace

/-! Early and late selection in two vending machines (← Coffee/coffeeCTree.v). -/

@[expose] public section
namespace Examples.Coffee
open Event CTree FixedPoint

inductive Op | Coin | ReqTea | ReqCoffee | Tea | Coffee
@[implicit_reducible] def E : Effect.{0} := ⟨Op, fun _ ↦ PUnit⟩
abbrev state := CTree.{0,0} E B2 PEmpty

def vending : state := .iter () fun _ ↦ CTree.trigger Op.Coin >>= fun _ ↦ CTree.br2
  (CTree.trigger Op.ReqTea >>= fun _ ↦ .vis Op.Tea fun _ ↦ pure (.inl ()))
  (CTree.trigger Op.ReqCoffee >>= fun _ ↦ .vis Op.Coffee fun _ ↦ pure (.inl ()))

def reapoff : state := .iter () fun _ ↦ CTree.br2
  (CTree.trigger Op.Coin >>= fun _ ↦ CTree.trigger Op.ReqTea >>= fun _ ↦
    .vis Op.Tea fun _ ↦ pure (.inl ()))
  (CTree.trigger Op.Coin >>= fun _ ↦ CTree.trigger Op.ReqCoffee >>= fun _ ↦
    .vis Op.Coffee fun _ ↦ pure (.inl ()))

private def emit (e : Op) (t : state) : state := .vis e fun _ ↦ t
private def menu (b : Bool) (t : state) :=
  emit (if b then .ReqTea else .ReqCoffee) (emit (if b then .Tea else .Coffee) (.guard t))
private def choice (k : Bool → state) : state := .br ⟨⟩ fun b ↦ k b.down

private theorem vending_head : vending.head = (emit .Coin (choice (menu · vending))).head := by
  change CTreeF.vis _ _ = CTreeF.vis _ _
  congr 1; funext x
  change CTree.br _ _ = CTree.br _ _
  congr 1; funext ⟨b⟩; cases b <;> rfl

private theorem reapoff_head : reapoff.head = (choice fun b ↦ emit .Coin (menu b reapoff)).head := by
  change CTreeF.br _ _ = CTreeF.br _ _
  congr 1; funext ⟨b⟩; cases b <;> rfl

private theorem emit_inv {l e t r} (h : trans l (emit e t) r) :
    l = Label.obs (E := E) e ⟨⟩ ∧ r = t := by
  obtain ⟨x, rfl, rfl⟩ := trans_vis_inv h
  exact ⟨rfl, rfl⟩

private theorem emit_trans (e : Op) (t : state) :
    CTree.trans (Label.obs (E := E) e ⟨⟩) (emit e t) t := trans_vis _ _

private theorem coin_v : CTree.trans (Label.obs (E := E) Op.Coin ⟨⟩) vending
    (choice (menu · vending)) :=
  (trans_iff_of_head_eq vending_head).2 (emit_trans _ _)

private theorem coin_r (b : Bool) : CTree.trans (Label.obs (E := E) Op.Coin ⟨⟩) reapoff
    (menu b reapoff) :=
  (trans_iff_of_head_eq reapoff_head).2 (trans_br (ULift.up b) (emit_trans _ _))

theorem distinguishable : ¬ vending ≲ reapoff := by
  intro h
  obtain ⟨_, r, hr, hmenu, rfl⟩ := ssim_unfold.1 h _ _ coin_v
  obtain ⟨⟨b⟩, hb⟩ := trans_br_inv ((trans_iff_of_head_eq reapoff_head).1 hr)
  obtain ⟨_, rfl⟩ := emit_inv hb
  have hn := ssim_br_l_inv hmenu (ULift.up (!b))
  obtain ⟨_, _, hbad, _, rfl⟩ := ssim_unfold.1 hn _ _ (emit_trans _ _)
  have he := (emit_inv hbad).1
  cases b <;> contradiction

theorem coffee_ssim : reapoff ≲ vending := by
  coinduction R hR ih
  apply (ss_of_head_eq reapoff_head vending_head).2
  apply step_ss_br_l
  rintro ⟨b⟩
  apply step_ss_vis_id
  intro _
  refine ⟨?_, rfl⟩
  step
  apply step_ss_br_r _ (ULift.up b)
  apply step_ss_vis_id
  intro _
  refine ⟨?_, rfl⟩
  step
  apply step_ss_vis_id
  exact fun _ ↦ ⟨sbisim_clos_ss hR _ _ _ _ (sb_guard _) ih (sbisim_symm (sb_guard _)), rfl⟩

private theorem trace_cons {s : Trace E} {t : state} {l s'} (hs : s.destruct = some (l, s'))
    (ht : has_trace s t) : ∃ a, trans l t a ∧ has_trace s' a := by
  have h := has_trace_unfold.1 ht
  dsimp only [htr, DFunLike.coe] at h
  simpa only [hs] using h

private theorem play {R : Rel (Trace E) state} {s : Trace E} {t : state} {l s'}
    (hs : s.destruct = some (l, s')) {a} (ht : trans l t a) (hr : R s' a) : htr R s t := by
  dsimp only [htr, DFunLike.coe]
  rw [hs]; exact ⟨a, ht, hr⟩

private theorem empty {R : Rel (Trace E) state} {s : Trace E} {t : state}
    (hs : s.destruct = none) : htr R s t := by
  dsimp only [htr, DFunLike.coe]
  rw [hs]; trivial

private theorem guarded_incl : tracincl (.guard vending) (.guard reapoff) := by
  unfold tracincl
  coinduction R hR ih
  intro s hv
  cases hs : s.destruct with
  | none => exact empty hs
  | some ls =>
    obtain ⟨l, s'⟩ := ls
    obtain ⟨a, ha, hv'⟩ := trace_cons hs hv
    obtain ⟨rfl, rfl⟩ := emit_inv ((trans_iff_of_head_eq vending_head).1 (trans_guard_inv ha))
    cases hs' : s'.destruct with
    | none => exact play hs (trans_guard (coin_r true)) (b_chain hR _ _ (empty hs'))
    | some ls' =>
      obtain ⟨l', s''⟩ := ls'
      obtain ⟨a, ha, hv''⟩ := trace_cons hs' hv'
      obtain ⟨⟨b⟩, hb⟩ := trans_br_inv ha
      obtain ⟨rfl, rfl⟩ := emit_inv hb
      apply play hs (trans_guard (coin_r b))
      step
      apply play hs' (emit_trans _ _)
      step
      cases hs'' : s''.destruct with
      | none => exact empty hs''
      | some ls'' =>
        obtain ⟨l'', tail⟩ := ls''
        obtain ⟨a, ha, hvEnd⟩ := trace_cons hs'' hv''
        obtain ⟨rfl, rfl⟩ := emit_inv ha
        exact play hs'' (emit_trans _ _) (ih tail hvEnd)

theorem coffee_traceq : traceq vending reapoff := by
  refine ⟨fun s h ↦ ?_, ssim_tracincl coffee_ssim⟩
  have add := ssim_unfold.2 (step_ss_guard_r (ssim_unfold.1 (ssim_refl vending)))
  have strip := ssim_unfold.2 (step_ss_guard_l (ssim_unfold.1 (ssim_refl reapoff)))
  exact ssim_tracincl strip s (guarded_incl s (ssim_tracincl add s h))

end Examples.Coffee
