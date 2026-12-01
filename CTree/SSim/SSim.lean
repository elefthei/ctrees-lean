/- SPDX-License-Identifier: MIT -/
module

public import CTree.Eq.SBisim

/-! Strong similarity and its proof rules (← Eq/SSim.v). -/

@[expose] public section
universe u v
namespace CTree
open Event (Effect)
open FixedPoint
variable {E F C D : Effect.{u}} {X Y : Type (max u v)}

def ssim (L : Label.{u,v} E → Label.{u,v} F → Prop) : Rel (CTree E C X) (CTree F D Y) :=
  OrderHom.gfp (ss L)

scoped infix:50 " ≲ " => ssim Eq

section
variable {L : Label.{u,v} E → Label.{u,v} F → Prop} {R : Rel (CTree E C X) (CTree F D Y)}
  {t t' : CTree E C X} {u u' : CTree F D Y}

theorem ssim_unfold : ssim L t u ↔ ss L (ssim L) t u :=
  ⟨gfp_pfp (b := ss L) t u, b_chain (gfp_chain (ss L)) t u⟩

theorem sbisim_clos_ss (hR : Chain (ss L) R) :
    ∀ t t' u' u, t ~ t' → R t' u' → u' ~ u → R t u := by
  refine tower (P := fun R : Rel (CTree E C X) (CTree F D Y) ↦
    ∀ t t' u' u, t ~ t' → R t' u' → u' ~ u → R t u) ?_ ?_ R hR
  · intro T ih t t' u' u ht hr hu
    exact Rel.sInf_apply.2 fun S hs ↦ ih S hs _ _ _ _ ht (Rel.sInf_apply.1 hr S hs) hu
  · intro S _ ih t t' u' u ht hr hu l a ha
    obtain ⟨_, a', ha', haa', rfl⟩ := (sbisim_unfold.1 ht).1 _ _ ha
    obtain ⟨l', b', hb', hab, hl⟩ := hr _ _ ha'
    obtain ⟨_, b, hb, hbb, rfl⟩ := (sbisim_unfold.1 hu).1 _ _ hb'
    exact ⟨l', b, hb, ih _ _ _ _ haa' hab hbb, hl⟩

theorem ss_of_head_eq (ht : t.head = t'.head) (hu : u.head = u'.head) :
    ss L R t u ↔ ss L R t' u' := by
  change (∀ l a, trans l t a → ∃ l' b, trans l' u b ∧ R a b ∧ L l l') ↔
    (∀ l a, trans l t' a → ∃ l' b, trans l' u' b ∧ R a b ∧ L l l')
  simp only [trans_iff_of_head_eq ht, trans_iff_of_head_eq hu]

theorem step_ss_vis (e : E.I) (f : F.I) (k : E.O e → CTree E C X) (k' : F.O f → CTree F D Y)
    (h : ∀ x, ∃ y, R (k x) (k' y) ∧ L (.obs e x) (.obs f y)) : ss L R (.vis e k) (.vis f k') := by
  intro _ _ ht
  obtain ⟨x, rfl, rfl⟩ := trans_vis_inv ht
  obtain ⟨y, hr, hl⟩ := h x
  exact ⟨_, _, trans_vis y k', hr, hl⟩

theorem step_ss_br_l (c : C.I) (k : C.O c → CTree E C X) (u) (h : ∀ x, ss L R (k x) u) :
    ss L R (.br c k) u := fun l a ha ↦ let ⟨x, hx⟩ := trans_br_inv ha; h x l a hx

theorem step_ss_br_r (d : D.I) (x : D.O d) (k : D.O d → CTree F D Y) (t) (h : ss L R t (k x)) :
    ss L R t (.br d k) := fun l a ha ↦
  let ⟨l', b, hb, hr, hl⟩ := h l a ha; ⟨l', b, trans_br x hb, hr, hl⟩

theorem step_ss_guard_l (h : ss L R t u) : ss L R (.guard t) u :=
  fun l a ha ↦ h l a (trans_guard_inv ha)

theorem step_ss_guard_r (h : ss L R t u) : ss L R t (.guard u) := fun l a ha ↦
  let ⟨l', b, hb, hr, hl⟩ := h l a ha; ⟨l', b, trans_guard hb, hr, hl⟩

theorem ssim_br_l_inv {c : C.I} {k : C.O c → CTree E C X} (h : ssim L (.br c k) u)
    (x : C.O c) : ssim L (k x) u :=
  ssim_unfold.2 fun l a ha ↦ ssim_unfold.1 h l a (trans_br x ha)
end

theorem step_ss_vis_id {L : Label.{u,v} E → Label.{u,v} E → Prop}
    {R : Rel (CTree E C X) (CTree E D Y)} (e : E.I) (k : E.O e → CTree E C X)
    (k' : E.O e → CTree E D Y) (h : ∀ x, R (k x) (k' x) ∧ L (.obs e x) (.obs e x)) :
    ss L R (.vis e k) (.vis e k') := step_ss_vis e e k k' fun x ↦ ⟨x, h x⟩

theorem ss_chain_refl {L : Label.{u,v} E → Label.{u,v} E → Prop}
    {R : Rel (CTree E C X) (CTree E C X)} (hL : ∀ l, L l l) (hR : Chain (ss L) R) : ∀ t, R t t :=
  refl_chain (b := ss L) (fun _ _ ih _ l a ha ↦ ⟨l, a, ha, ih a, hL l⟩) R hR

theorem ssim_refl (t : CTree E C X) : t ≲ t := ss_chain_refl (fun _ ↦ rfl) (gfp_chain _) t

theorem ssim_bind_chain {R : Rel (CTree E C Y) (CTree E C Y)} (hR : Chain (ss Eq) R)
    {t₁ t₂ : CTree E C X} {k₁ k₂ : X → CTree E C Y} (h : t₁ ≲ t₂) (hk : ∀ x, R (k₁ x) (k₂ x)) :
    R (t₁ >>= k₁) (t₂ >>= k₂) := by
  refine tower (P := fun R : Rel (CTree E C Y) (CTree E C Y) ↦
    ∀ (t u : CTree E C X) (k k' : X → CTree E C Y), t ≲ u → (∀ x, R (k x) (k' x)) →
      R (t >>= k) (u >>= k')) ?_ ?_ R hR t₁ t₂ k₁ k₂ h hk
  · intro T ih t u k k' h hk
    exact Rel.sInf_apply.2 fun S hs ↦ ih S hs _ _ _ _ h fun x ↦ Rel.sInf_apply.1 (hk x) S hs
  · intro S hs ih t u k k' h hk
    exact ss_bind_step (ssim_unfold.1 h)
      (fun a b hab ↦ ih a b k k' hab fun x ↦ b_chain hs _ _ (hk x)) hk

end CTree
