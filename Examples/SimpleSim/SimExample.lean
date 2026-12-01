/- SPDX-License-Identifier: MIT -/
module

public import CTree.SSim.SSim

/-! Simulating alternating output with a nondeterministic printer (← SimpleSim/SimExample.v). -/

@[expose] public section
namespace Examples.SimpleSim
open Event CTree FixedPoint

@[implicit_reducible] def PrintE : Effect.{0} := ⟨Bool, fun _ ↦ PUnit⟩
abbrev T := CTree.{0,0} PrintE B2 PEmpty

def t : T := .iter () fun _ ↦ .vis true fun _ ↦ .vis false fun _ ↦ pure (.inl ())
def u : T := .iter () fun _ ↦ .br' (B₁ := B2) ⟨⟩ fun b ↦ .vis b.down fun _ ↦ pure (.inl ())
def u' : T := .iter () fun _ ↦
  CTree.br2 (CTree.trigger true) (CTree.trigger false) >>= fun _ ↦ pure (.inl ())

theorem unfold_t : t ~ .vis true fun _ ↦ .vis false fun _ ↦ t := by
  apply sbisim_trans sbisim_iter_unfold
  change CTree.vis (E := PrintE) true (fun _ ↦ .vis false fun _ ↦ .guard t) ~ _
  exact sb_vis _ fun _ ↦ sb_vis _ fun _ ↦ sb_guard t

theorem unfold_u : u ~ .br' (B₁ := B2) ⟨⟩ fun b ↦ .vis b.down fun _ ↦ u := by
  apply sbisim_trans sbisim_iter_unfold
  apply sb_br_id
  intro b
  change CTree.vis (E := PrintE) b.down (fun _ ↦ .guard u) ~ _
  exact sb_vis _ fun _ ↦ sb_guard u

theorem unfold_u' : u' ~ CTree.br2 (CTree.trigger true) (CTree.trigger false) >>= fun _ ↦
    .guard u' := by
  apply sbisim_trans sbisim_iter_unfold
  rw [bind_assoc]
  exact sbisim_refl _

theorem sim_t_u : t ≲ u := by
  coinduction R hR ih
  apply sbisim_clos_ss (.step hR) _ _ _ _ unfold_t _ (sbisim_symm unfold_u)
  apply step_ss_br_r _ (ULift.up true)
  apply step_ss_vis_id
  intro _
  refine ⟨?_, rfl⟩
  apply sbisim_clos_ss hR _ _ _ _ (sbisim_refl _) _ (sbisim_symm unfold_u)
  step
  apply step_ss_br_r _ (ULift.up false)
  exact step_ss_vis_id _ _ _ fun _ ↦ ⟨ih, rfl⟩

theorem bisim_u_u' : u ~ u' := by
  coinduction R hR ih
  apply sbisim_clos_sb (.step hR) _ _ _ _ unfold_u _ (sbisim_symm unfold_u')
  apply step_sb_br_id_gen
  rintro ⟨b⟩
  cases b <;> apply step_sb_vis_id_gen <;> intro x <;>
    exact ⟨sbisim_clos_sb hR _ _ _ _ (sbisim_refl _) ih (sbisim_symm (sb_guard u')), rfl⟩

end Examples.SimpleSim
