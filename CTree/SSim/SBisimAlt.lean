/- SPDX-License-Identifier: MIT -/
module

public import CTree.SSim.IterFacts

/-!
# Alternative strong bisimulation

A silent branch or guard advances the simulation in just one direction. An observable step
restores both directions (← `Eq/Epsilon.v`, `Eq/SSimAlt.v`, `Eq/SBisimAlt.v`).
-/

@[expose] public section
universe u v

namespace CTree
open Event (Effect)
open Coinduction

variable {E F C D : Effect.{u}} {X Y : Type (max u v)}

/-- The head is a return, a visible event, or a step. -/
inductive productive : CTree.{u,v} E C X → Prop
  | ret {t r} : Exposes t (.ret r) → productive t
  | vis {t e k} : Exposes t (.vis e k) → productive t
  | step {t u} : Exposes t (.step u) → productive t

/-- Reachability through finitely many silent branches and guards. -/
inductive epsilon : CTree.{u,v} E C X → CTree.{u,v} E C X → Prop
  | id (t) : epsilon t t
  | br {t c k} (x : C.O c) {u} : Exposes t (.br c k) → epsilon (k x) u → epsilon t u
  | guard {t t' u} : Exposes t (.guard t') → epsilon t' u → epsilon t u

/-- An observable challenge uses `R`; a silent one uses `Reps`. -/
def ss'_gen (L : Label.{u,v} E → Label.{u,v} F → Prop)
    (R Reps : Rel (CTree E C X) (CTree F D Y)) (t : CTree E C X) (u : CTree F D Y) : Prop :=
  (productive t → ss L R t u) ∧
  (∀ c k, Exposes t (.br c k) → ∀ x, ∃ u', epsilon u u' ∧ Reps (k x) u') ∧
  (∀ t', Exposes t (.guard t') → ∃ u', epsilon u u' ∧ Reps t' u')

section
variable {L : Label.{u,v} E → Label.{u,v} F → Prop}
  {R S R' S' : Rel (CTree E C X) (CTree F D Y)} {t : CTree E C X} {u : CTree F D Y}

theorem ss'_gen_mon (hR : R ≤ R') (hS : S ≤ S') (h : ss'_gen L R S t u) :
    ss'_gen L R' S' t u := by
  refine ⟨fun hp ↦ (ss L).mono hR _ _ (h.1 hp), ?_, ?_⟩
  · intro c k ht x
    obtain ⟨u', hu, hs⟩ := h.2.1 c k ht x
    exact ⟨u', hu, hS _ _ hs⟩
  · intro t' ht
    obtain ⟨u', hu, hs⟩ := h.2.2 t' ht
    exact ⟨u', hu, hS _ _ hs⟩

end

/-- Bisimulation game with a distinguished direction for silent moves. -/
def sb' (L : Label.{u,v} E → Label.{u,v} F → Prop) :
    (Bool → Rel (CTree E C X) (CTree F D Y)) →o (Bool → Rel (CTree E C X) (CTree F D Y)) where
  toFun R side t u :=
    (side = true → ss'_gen L (fun t u ↦ ∀ s, R s t u) (R true) t u) ∧
    (side = false → ss'_gen (flip L) (fun u t ↦ ∀ s, R s t u) (flip (R false)) u t)
  monotone' _ _ h _ _ _ H :=
    ⟨fun e ↦ ss'_gen_mon (fun _ _ h' s ↦ h s _ _ (h' s)) (h true) (H.1 e),
     fun e ↦ ss'_gen_mon (fun _ _ h' s ↦ h s _ _ (h' s)) (fun u t ↦ h false t u) (H.2 e)⟩

/-- Alternative strong bisimilarity requires both directions at the root. -/
def sbisim' (L : Label.{u,v} E → Label.{u,v} F → Prop) (t : CTree E C X) (u : CTree F D Y) :
    Prop := ∀ side, gfp (sb' L) side t u

section Equivalence
variable {L : Label.{u,v} E → Label.{u,v} F → Prop}
  {R S : Rel (CTree E C X) (CTree F D Y)} {t : CTree E C X} {u : CTree F D Y}

private theorem ss'_gen_of_ss (h : ss L R t u) : ss'_gen L R (ss L R) t u := by
  refine ⟨fun _ ↦ h, ?_, ?_⟩
  · intro c k ht x
    exact ⟨u, .id u, fun l t' h' ↦ h l t' (ht.trans_iff.2 (trans.br x h'))⟩
  · intro t' ht
    exact ⟨u, .id u, fun l t'' h' ↦ h l t'' (ht.trans_iff.2 (trans.guard h'))⟩

private theorem epsilon_prefix {a b d : CTree E C X} {l : Label.{u,v} E}
    (h : epsilon a b) (hd : trans l b d) : trans l a d := by
  induction h with
  | id => exact hd
  | br x ht _ ih => exact ht.trans_iff.2 (trans.br x (ih hd))
  | guard ht _ ih => exact ht.trans_iff.2 (trans.guard (ih hd))

/-- Follow the silent challenges along the derivation of the attacker's transition. -/
private theorem ss_of_ss'_gen (hS : ∀ t u, S t u → ss'_gen L R S t u) : S ≤ ss L R := by
  have go {l o a} (d : HeadStep (E := E) (B := C) (R := X) l o a) :
      ∀ {t u}, Exposes t o → S t u → ∃ l' b, trans l' u b ∧ R a b ∧ L l l' := by
    induction d using HeadStep.induct with
    | br x _ ih =>
      intro t u ht h
      obtain ⟨u', he, hs⟩ := (hS _ _ h).2.1 _ _ ht x
      obtain ⟨l', b, hb, hr⟩ := ih (Exposes.complete _) hs
      exact ⟨l', b, epsilon_prefix he hb, hr⟩
    | guard _ ih =>
      intro t u ht h
      obtain ⟨u', he, hs⟩ := (hS _ _ h).2.2 _ ht
      obtain ⟨l', b, hb, hr⟩ := ih (Exposes.complete _) hs
      exact ⟨l', b, epsilon_prefix he hb, hr⟩
    | step => exact fun ht h ↦ (hS _ _ h).1 (.step ht) _ _ (ht.trans_iff.2 .step)
    | obs x => exact fun ht h ↦ (hS _ _ h).1 (.vis ht) _ _ (ht.trans_iff.2 (.obs x))
    | val => exact fun ht h ↦ (hS _ _ h).1 (.ret ht) _ _ (ht.trans_iff.2 .val)
  exact fun t _ h _ _ ht ↦ go (trans_iff_headStep.1 ht) (Exposes.complete t) h

/-- The side-indexed game characterizes the usual strong bisimilarity. -/
theorem sbisim_sbisim' : sbisim L t u ↔ sbisim' L t u := by
  constructor
  · let Q : Bool → Rel (CTree E C X) (CTree F D Y) := fun s t u ↦
      if s then ss L (sbisim L) t u else ss (flip L) (flip (sbisim L)) u t
    have both {t u} (h : sbisim L t u) : ∀ s, Q s t u := by
      intro s
      cases s
      · exact (sbisim_unfold.1 h).2
      · exact (sbisim_unfold.1 h).1
    suffices ∀ s t u, Q s t u → gfp (sb' L) s t u from fun h s ↦ this s t u (both h s)
    coinduction R H
    intro s t u h
    have hR {t u} (h : sbisim L t u) s : R s t u := H s t u (both h s)
    constructor <;> rintro rfl
    · exact ss'_gen_mon (fun _ _ ↦ hR) (H true) (ss'_gen_of_ss h)
    · exact ss'_gen_mon (fun _ _ ↦ hR) (fun _ _ ↦ H false _ _) (ss'_gen_of_ss h)
  · revert t u
    coinduction R H
    intro t u h
    constructor
    · refine (ss L).mono (fun _ _ ↦ H) _ _ (ss_of_ss'_gen (S := gfp (sb' L) true) ?_ t u (h true))
      intro _ _ ht
      step at ht
      exact ht.1 rfl
    · refine (ss (flip L)).mono (fun _ _ ↦ H) _ _
        (ss_of_ss'_gen (S := flip (gfp (sb' L) false)) ?_ u t (h false))
      intro _ _ hu
      step at hu
      exact hu.2 rfl

end Equivalence

section Constructors
variable {L : Label.{u,v} E → Label.{u,v} F → Prop}
  {R : Bool → Rel (CTree E C X) (CTree F D Y)} {t : CTree E C X} {u : CTree F D Y}

private theorem ss'_gen_br {A B : Rel (CTree E C X) (CTree F D Y)}
    {c : C.I} {k : C.O c → CTree E C X} {d : D.I} {k' : D.O d → CTree F D Y}
    (ht : Exposes t (.br c k)) (hu : Exposes u (.br d k'))
    (h : ∀ x, ∃ y, B (k x) (k' y)) : ss'_gen L A B t u := by
  constructor
  · intro hp
    cases hp with | ret e | vis e | step e => cases ht.head_eq.symm.trans e.head_eq
  constructor
  · intro c' k'' e
    cases ht.head_eq.symm.trans e.head_eq
    intro x
    obtain ⟨y, hy⟩ := h x
    exact ⟨_, .br y hu (.id _), hy⟩
  · intro _ e
    cases ht.head_eq.symm.trans e.head_eq

theorem step_sb'_br {c : C.I} {k : C.O c → CTree E C X} {d : D.I}
    {k' : D.O d → CTree F D Y} (ht : Exposes t (.br c k)) (hu : Exposes u (.br d k'))
    (side : Bool) (h₁ : ∀ x, ∃ y, R side (k x) (k' y)) (h₂ : ∀ y, ∃ x, R side (k x) (k' y)) :
    sb' L R side t u := by
  constructor <;> rintro rfl
  · exact ss'_gen_br ht hu h₁
  · exact ss'_gen_br hu ht h₂

private theorem ss'_gen_guard {A B : Rel (CTree E C X) (CTree F D Y)} (h : B t u) :
    ss'_gen L A B (.guard t) (.guard u) := by
  constructor
  · intro hp
    cases hp with | ret e | vis e | step e => cases e.head_eq
  constructor
  · intro c k e
    cases e.head_eq
  · intro t' e
    cases e.head_eq
    exact ⟨u, .guard (Exposes.complete _) (.id _), h⟩

theorem step_sb'_guard (side : Bool) (h : R side t u) : sb' L R side (.guard t) (.guard u) := by
  constructor <;> rintro rfl <;> exact ss'_gen_guard h

private theorem ss'_gen_vis_id {L : Label.{u,v} E → Label.{u,v} E → Prop}
    {A B : Rel (CTree E C X) (CTree E D Y)} (e : E.I) (k : E.O e → CTree E C X)
    (k' : E.O e → CTree E D Y) (h : ∀ x, A (k x) (k' x) ∧ L (.obs e x) (.obs e x)) :
    ss'_gen L A B (.vis e k) (.vis e k') := by
  refine ⟨fun _ l a ha ↦ ?_, ?_, ?_⟩
  · obtain ⟨x, rfl, rfl⟩ := trans_vis_inv ha
    exact ⟨_, _, trans.obs x, h x⟩
  · intro c k he
    cases he.head_eq
  · intro t' he
    cases he.head_eq

theorem step_sb'_vis_id {L : Label.{u,v} E → Label.{u,v} E → Prop}
    {R : Bool → Rel (CTree E C X) (CTree E D Y)} (e : E.I) (k : E.O e → CTree E C X)
    (k' : E.O e → CTree E D Y)
    (h : ∀ x, (∀ s, R s (k x) (k' x)) ∧ L (.obs e x) (.obs e x)) (side : Bool) :
    sb' L R side (.vis e k) (.vis e k') := by
  constructor <;> intro _
  · exact ss'_gen_vis_id e k k' h
  · exact ss'_gen_vis_id e k' k h

end Constructors

/-! ## `sbisim' Eq` as a congruence

Each rule is its `~` counterpart carried across `sbisim_sbisim'`. The tags make `rfl`, `symm`,
`calc`, `gcongr` and `grw` work on `sbisim' Eq` goals. -/

section Congruence
variable {I : Type (max u v)} {t u w : CTree E C X}

@[refl] theorem sbisim'_refl (t : CTree E C X) : sbisim' Eq t t := sbisim_sbisim'.1 (sbisim_refl t)

@[symm] theorem sbisim'_symm (h : sbisim' Eq t u) : sbisim' Eq u t :=
  sbisim_sbisim'.1 (sbisim_symm (sbisim_sbisim'.2 h))

theorem sbisim'_trans (h₁ : sbisim' Eq t u) (h₂ : sbisim' Eq u w) : sbisim' Eq t w :=
  sbisim_sbisim'.1 (sbisim_trans (sbisim_sbisim'.2 h₁) (sbisim_sbisim'.2 h₂))

instance : IsTrans (CTree E C X) (sbisim' Eq) := ⟨fun _ _ _ => sbisim'_trans⟩

@[gcongr] theorem sbisim'_bind {t₁ t₂ : CTree E C X} {k₁ k₂ : X → CTree E C Y}
    (h₁ : sbisim' Eq t₁ t₂) (h₂ : ∀ x, sbisim' Eq (k₁ x) (k₂ x)) :
    sbisim' Eq (t₁ >>= k₁) (t₂ >>= k₂) :=
  sbisim_sbisim'.1 (sb_bind (sbisim_sbisim'.2 h₁) fun x ↦ sbisim_sbisim'.2 (h₂ x))

@[gcongr] theorem sbisim'_vis (e : E.I) {k k' : E.O e → CTree E C X}
    (h : ∀ x, sbisim' Eq (k x) (k' x)) : sbisim' Eq (.vis e k) (.vis e k') :=
  sbisim_sbisim'.1 (sb_vis e fun x ↦ sbisim_sbisim'.2 (h x))

@[gcongr] theorem sbisim'_br (c : C.I) {k k' : C.O c → CTree E C X}
    (h : ∀ x, sbisim' Eq (k x) (k' x)) : sbisim' Eq (.br c k) (.br c k') :=
  sbisim_sbisim'.1 (sb_br_id c k k' fun x ↦ sbisim_sbisim'.2 (h x))

@[gcongr] theorem sbisim'_brS (c : C.I) {k k' : C.O c → CTree E C X}
    (h : ∀ x, sbisim' Eq (k x) (k' x)) : sbisim' Eq (.brS c k) (.brS c k') :=
  sbisim_sbisim'.1 (sb_brS_id c k k' fun x ↦ sbisim_sbisim'.2 (h x))

@[gcongr] theorem sbisim'_step (h : sbisim' Eq t u) : sbisim' Eq (.step t) (.step u) :=
  sbisim_sbisim'.1 (sb_step (sbisim_sbisim'.2 h))

@[gcongr] theorem sbisim'_guard (h : sbisim' Eq t u) : sbisim' Eq (.guard t) (.guard u) :=
  sbisim_sbisim'.1 (sb_guard_lr (sbisim_sbisim'.2 h))

@[gcongr] theorem sbisim'_iter {s s' : I → CTree E C (I ⊕ X)}
    (h : ∀ i, sbisim' Eq (s i) (s' i)) (i : I) : sbisim' Eq (.iter i s) (.iter i s') :=
  sbisim_sbisim'.1 (sbisim_eq_iter (fun j ↦ sbisim_sbisim'.2 (h j)) i)

end Congruence
end CTree
