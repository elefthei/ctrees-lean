/- SPDX-License-Identifier: MIT -/
module

public import Examples.CCS.Syntax

/-! CCS operational semantics and strong bisimulation (← CCS/Operational.v). -/

@[expose] public section
namespace Examples.CCS.Operational
open CTree.FixedPoint

def use_channel (c : chan) : Option action → Bool
  | some (.Send d) | some (.Rcv d) => c == d
  | none => false

inductive step : Option action → term → term → Prop
  | SAct : step (some a) (.ActionT a P) P
  | STau : step none (.TauT P) P
  | SSumL : step a P P' → step a (.PlusT P Q) P'
  | SSumR : step a Q Q' → step a (.PlusT P Q) Q'
  | SParL : step a P P' → step a (.ParaT P Q) (.ParaT P' Q)
  | SParR : step a Q Q' → step a (.ParaT P Q) (.ParaT P Q')
  | SPar : step (some a) P P' → step (some (op a)) Q Q' → step none (.ParaT P Q) (.ParaT P' Q')
  | SRes : step a P P' → use_channel c a = false → step a (.RestrictT c P) (.RestrictT c P')
  | SRep : step a (.ParaT P (.rep P)) P' → step a (.rep P) P'

open Ex

theorem ex1 (P Q) : step none (ex P Q) (.RestrictT a (.ParaT P Q)) :=
  .SRes (.SPar (.SSumL .SAct) .SAct) rfl

theorem ex2 (P Q) : step (some (.Send b)) (ex P Q)
    (.RestrictT a (.ParaT .DoneT (.ActionT (.Rcv a) Q))) :=
  .SRes (.SParL (.SSumR .SAct)) rfl

private theorem action_label (h : step l (.ActionT x P) P') : l = some x := by cases h; rfl

theorem ex3 (P Q R α) (h : step α (ex P Q) R) :
    (α = none ∧ R = .RestrictT a (.ParaT P Q)) ∨
    (α = some (.Send b) ∧ R = .RestrictT a (.ParaT .DoneT (.ActionT (.Rcv a) Q))) := by
  unfold ex at h
  cases h with
  | SRes h hc =>
    repeat' first | assumption | contradiction | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
                  | cases ‹step _ (.ParaT _ _) _› | cases ‹step _ (.PlusT _ _) _›
                  | cases ‹step _ (.ActionT _ _) _›
    exact (by decide : op (.Send Ex.b) ≠ .Rcv Ex.a) (Option.some.inj (action_label ‹step _ _ _›))
      |>.elim

def s : Rel term term →o Rel term term where
  toFun R p q := ∀ l p', step l p p' → ∃ q', step l q q' ∧ R p' q'
  monotone' _ _ h _ _ hp l p' ht := by
    obtain ⟨q', hq, hr⟩ := hp l p' ht
    exact ⟨q', hq, h _ _ hr⟩

def b : Rel term term →o Rel term term where
  toFun R p q := s R p q ∧ s (flip R) q p
  monotone' _ _ h _ _ hp := ⟨s.mono h _ _ hp.1, s.mono (fun x y ↦ h y x) _ _ hp.2⟩

def bisim : Rel term term := OrderHom.gfp b

end Examples.CCS.Operational
