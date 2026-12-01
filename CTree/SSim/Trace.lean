/- SPDX-License-Identifier: MIT -/
module

public import CTree.SSim.SSim
public import Mathlib.Data.Seq.Defs

/-! Finite and infinite traces of labelled transitions (← Eq/Trace.v). -/

@[expose] public section
universe u v
namespace CTree
open FixedPoint
open Event (Effect)
variable {E C D : Effect.{u}} {X Y : Type (max u v)}

abbrev Trace (E : Effect.{u}) : Type (max u v + 1) := Stream'.Seq (Label.{u,v} E)

def htr : Rel (Trace.{u,v} E) (CTree E C X) →o Rel (Trace.{u,v} E) (CTree E C X) where
  toFun R s t := match s.destruct with
    | none => True
    | some (l, s') => ∃ t', trans l t t' ∧ R s' t'
  monotone' _ _ h s t ht := by
    dsimp only at ht ⊢
    cases hs : s.destruct <;> simp only [hs] at ht
    · trivial
    · obtain ⟨a, ha, hr⟩ := ht
      exact ⟨a, ha, h _ _ hr⟩

def has_trace : Rel (Trace.{u,v} E) (CTree E C X) := OrderHom.gfp htr

def tracincl (t : CTree.{u,v} E C X) (t' : CTree.{u,v} E D Y) : Prop :=
  ∀ s, has_trace s t → has_trace s t'

def traceq (t : CTree.{u,v} E C X) (t' : CTree.{u,v} E D Y) : Prop :=
  tracincl t t' ∧ tracincl t' t

theorem has_trace_unfold {s : Trace.{u,v} E} {t : CTree E C X} :
    has_trace s t ↔ htr has_trace s t :=
  ⟨gfp_pfp (b := htr) s t, b_chain (gfp_chain htr) s t⟩

theorem ssim_tracincl {t t' : CTree.{u,v} E C X} (h : t ≲ t') : tracincl t t' := by
  unfold tracincl
  revert t t'
  coinduction R _ ih
  intro t t' h s hs
  have ht := has_trace_unfold.1 hs
  change (match s.destruct with
    | none => True | some (l, s') => ∃ a, trans l t a ∧ has_trace s' a) at ht
  change match s.destruct with | none => True | some (l, s') => ∃ b, trans l t' b ∧ R s' b
  revert ht
  cases s.destruct <;> intro ht
  · trivial
  · obtain ⟨a, ha, hs'⟩ := ht
    obtain ⟨_, b, hb, hab, rfl⟩ := ssim_unfold.1 h _ _ ha
    exact ⟨b, hb, ih hab _ hs'⟩

end CTree
