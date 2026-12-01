/- SPDX-License-Identifier: MIT -/
module

public import CTree.SSim.SBisimAlt
public import CTree.SSim.IterFacts

/-! Alternative bisimulation can step through a silent branch (← AltBisim/BisimExample.v). -/

@[expose] public section
namespace Examples.AltBisim
open Event CTree FixedPoint

@[implicit_reducible] def PrintE : Effect.{0} := ⟨Bool, fun _ ↦ PUnit⟩
abbrev T := CTree.{0,0} PrintE B2 PEmpty

def t : T := .iter () fun _ ↦
  CTree.br2 (pure (.inl ())) (CTree.trigger true >>= fun _ ↦ pure (.inl ()))
def u : T := .iter () fun _ ↦
  CTree.br2 (CTree.trigger true >>= fun _ ↦ pure (.inl ())) (pure (.inl ()))

theorem unfold_t : t ~ CTree.br2 t (CTree.trigger true >>= fun _ ↦ t) := by
  apply sbisim_trans sbisim_iter_unfold
  apply sb_br_id
  rintro ⟨b⟩
  cases b
  · apply sb_vis; exact fun _ ↦ sb_guard t
  · exact sb_guard t

theorem unfold_u : u ~ CTree.br2 (CTree.trigger true >>= fun _ ↦ u) u := by
  apply sbisim_trans sbisim_iter_unfold
  apply sb_br_id
  rintro ⟨b⟩
  cases b
  · exact sb_guard u
  · apply sb_vis; exact fun _ ↦ sb_guard u

theorem bisim_t_u : t ~ u := by
  apply sbisim_sbisim'.2
  unfold sbisim'
  coinduction R hR ih
  intro side
  apply step_sb'_br (exposes_iff_head.2 rfl) (exposes_iff_head.2 rfl)
  · rintro ⟨b⟩
    refine ⟨⟨!b⟩, ?_⟩
    cases b
    · step
      apply step_sb'_vis_id
      refine fun _ ↦ ⟨fun s ↦ ?_, rfl⟩
      step
      exact step_sb'_guard s (ih s)
    · step
      exact step_sb'_guard side (ih side)
  · rintro ⟨b⟩
    refine ⟨⟨!b⟩, ?_⟩
    cases b
    · step
      exact step_sb'_guard side (ih side)
    · step
      apply step_sb'_vis_id
      refine fun _ ↦ ⟨fun s ↦ ?_, rfl⟩
      step
      exact step_sb'_guard s (ih s)

theorem bisim_t'_u'_simple : t ~ u := sbisim_eq_iter (fun _ ↦ br2_commut _ _) ()

end Examples.AltBisim
