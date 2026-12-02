/- SPDX-License-Identifier: MIT -/
module

public import CTree.Eq.Trans
public import CTree.Eq.FixedPoint

/-!
# Strong bisimulation

`sb L` is the strong bisimulation functor: a simulation game played in both directions, labels
related by `L`. `sbisim L` is its greatest fixed point (← `Eq/SBisim.v`).

Rocq `step` on a goal `sbisim L t u` is `sbisim_unfold.2`; on a hypothesis it is
`sbisim_unfold.1`. Coinduction is the `coinduction R hR CIH` tactic; `step` unfolds `R t u`.

Rocq's `Proper` instances for `~` are `@[gcongr]` rules: `gcongr` reduces a goal to its
subtrees, and `grw [h]` rewrites with `h : t ~ u` below the tagged operations. `rfl`, `symm` and
`calc` also work on `~`.
-/

@[expose] public section
universe u v w

namespace CTree
open Event (Effect)
open CTree.FixedPoint

variable {E F C D : Effect.{u}} {X Y X' Y' : Type (max u v)}

/-- The forward half of the bisimulation game. -/
def ss (L : Label.{u,v} E → Label.{u,v} F → Prop) :
    Rel (CTree E C X) (CTree F D Y) →o Rel (CTree E C X) (CTree F D Y) where
  toFun R t u := ∀ l t', trans l t t' → ∃ l' u', trans l' u u' ∧ R t' u' ∧ L l l'
  monotone' _ _ h _ _ H l t' ht :=
    let ⟨l', u', h₁, h₂, h₃⟩ := H l t' ht
    ⟨l', u', h₁, h _ _ h₂, h₃⟩

/-- The strong bisimulation functor. -/
def sb (L : Label.{u,v} E → Label.{u,v} F → Prop) :
    Rel (CTree E C X) (CTree F D Y) →o Rel (CTree E C X) (CTree F D Y) where
  toFun R t u := ss L R t u ∧ ss (flip L) (flip R) u t
  monotone' _ _ h t u H := ⟨(ss L).mono h t u H.1, (ss (flip L)).mono (fun a b => h b a) u t H.2⟩

/-- Strong bisimulation. -/
def sbisim (L : Label.{u,v} E → Label.{u,v} F → Prop) : Rel (CTree E C X) (CTree F D Y) :=
  OrderHom.gfp (sb L)

/-- Strong bisimulation with equal labels. -/
scoped infix:50 " ~ " => sbisim Eq

section Heterogeneous
variable {L : Label.{u,v} E → Label.{u,v} F → Prop} {R : Rel (CTree E C X) (CTree F D Y)}
  {t : CTree E C X} {u : CTree F D Y}

theorem sbisim_unfold : sbisim L t u ↔ sb L (sbisim L) t u :=
  ⟨fun h => gfp_pfp (b := sb L) t u h, fun h => b_chain (gfp_chain (sb L)) t u h⟩

/-- Stuck trees are bisimilar. -/
theorem isStuck_sb (ht : isStuck t) (hu : isStuck u) : sb L R t u :=
  ⟨fun l v h => (ht l v h).elim, fun l v h => (hu l v h).elim⟩

/-- Up-to-`~` on both sides is valid for chain elements of `sb L`. -/
theorem sbisim_clos_sb (hR : Chain (sb L) R) :
    ∀ (t t' : CTree E C X) (u' u : CTree F D Y), t ~ t' → R t' u' → u' ~ u → R t u := by
  refine tower (P := fun R : Rel (CTree E C X) (CTree F D Y) =>
    ∀ t t' u' u, t ~ t' → R t' u' → u' ~ u → R t u) ?_ ?_ R hR
  · intro T hT t t' u' u h₁ h₂ h₃
    exact Rel.sInf_apply.2 fun R hR => hT R hR t t' u' u h₁ (Rel.sInf_apply.1 h₂ R hR) h₃
  · intro R _ ih t t' u' u h₁ h₂ h₃
    refine ⟨fun l t₁ ht₁ => ?_, fun l u₁ hu₁ => ?_⟩
    · obtain ⟨_, t₁', ht₁', hs₁, rfl⟩ := (sbisim_unfold.1 h₁).1 l t₁ ht₁
      obtain ⟨l', u₁', hu₁', hR', hl⟩ := h₂.1 l t₁' ht₁'
      obtain ⟨_, u₁, hu₁, hs₂, rfl⟩ := (sbisim_unfold.1 h₃).1 l' u₁' hu₁'
      exact ⟨l', u₁, hu₁, ih _ _ _ _ hs₁ hR' hs₂, hl⟩
    · obtain ⟨l₁, u₁', hu₁', hs₂, e₁⟩ := (sbisim_unfold.1 h₃).2 l u₁ hu₁
      obtain ⟨l', t₁', ht₁', hR', hl⟩ := h₂.2 l₁ u₁' hu₁'
      obtain ⟨l₂, t₁, ht₁, hs₁, e₂⟩ := (sbisim_unfold.1 h₁).2 l' t₁' ht₁'
      exact ⟨l₂, t₁, ht₁, ih _ _ _ _ hs₁ hR' hs₂, e₂ ▸ e₁ ▸ hl⟩

/-- `sb` from two simulations. -/
theorem ss_sb (h₁ : ss L R t u) (h₂ : ss (flip L) (flip R) u t) : sb L R t u := ⟨h₁, h₂⟩

end Heterogeneous

theorem lift_sbisim {t : CTree E C X} {u : CTree E D Y} (h : t ~ u) :
    CTree.lift.{u,v,w} t ~ CTree.lift u := by
  revert t u
  coinduction R _ ih
  intro t u h
  constructor
  · intro l a ha
    obtain ⟨l₀, t', rfl, rfl, ht'⟩ := trans_lift.1 ha
    obtain ⟨_, u', hu', h', rfl⟩ := (sbisim_unfold.1 h).1 _ _ ht'
    exact ⟨_, _, trans_lift.2 ⟨_, _, rfl, rfl, hu'⟩, ih h', rfl⟩
  · intro l b hb
    obtain ⟨l₀, u', rfl, rfl, hu'⟩ := trans_lift.1 hb
    obtain ⟨_, t', ht', h', rfl⟩ := (sbisim_unfold.1 h).2 _ _ hu'
    exact ⟨_, _, trans_lift.2 ⟨_, _, rfl, rfl, ht'⟩, ih h', rfl⟩

section Homogeneous
variable {L : Label.{u,v} E → Label.{u,v} E → Prop} {R : Rel (CTree E C X) (CTree E C X)}

theorem sb_chain_refl (hL : ∀ l, L l l) (hR : Chain (sb L) R) : ∀ t, R t t :=
  refl_chain (b := sb L) (fun _ _ ih _ =>
    ⟨fun l t' ht => ⟨l, t', ht, ih t', hL l⟩, fun l t' ht => ⟨l, t', ht, ih t', hL l⟩⟩) R hR

theorem sb_symm (hL : ∀ l l', L l l' → L l' l) (hR : ∀ t u, R t u → R u t) {t u : CTree E C X}
    (h : sb L R t u) : sb L R u t :=
  ⟨fun l u' hu => let ⟨l', t', h₁, h₂, h₃⟩ := h.2 l u' hu; ⟨l', t', h₁, hR _ _ h₂, hL _ _ h₃⟩,
   fun l t' ht => let ⟨l', u', h₁, h₂, h₃⟩ := h.1 l t' ht; ⟨l', u', h₁, hR _ _ h₂, hL _ _ h₃⟩⟩

theorem sb_chain_symm (hL : ∀ l l', L l l' → L l' l) (hR : Chain (sb L) R) :
    ∀ t u, R t u → R u t :=
  symm_chain (b := sb L) (fun _ _ ih _ _ => sb_symm hL ih) R hR

theorem sb_chain_trans (hL : ∀ l₁ l₂ l₃, L l₁ l₂ → L l₂ l₃ → L l₁ l₃) (hR : Chain (sb L) R) :
    ∀ t u v, R t u → R u v → R t v :=
  trans_chain (b := sb L) (fun _ _ ih _ _ _ htu huv =>
    ⟨fun l t' ht =>
      let ⟨l', u', hu, htu', hl⟩ := htu.1 l t' ht
      let ⟨l'', v', hv, huv', hl'⟩ := huv.1 l' u' hu
      ⟨l'', v', hv, ih _ _ _ htu' huv', hL _ _ _ hl hl'⟩,
     fun l v' hv =>
      let ⟨l', u', hu, huv', hl⟩ := huv.2 l v' hv
      let ⟨l'', t', ht, htu', hl'⟩ := htu.2 l' u' hu
      ⟨l'', t', ht, ih _ _ _ htu' huv', hL _ _ _ hl' hl⟩⟩) R hR

theorem sb_chain_equivalence (hL : Equivalence L) (hR : Chain (sb L) R) : Equivalence R :=
  ⟨sb_chain_refl hL.refl hR, sb_chain_symm (L := L) (fun _ _ h => hL.symm h) hR _ _,
   sb_chain_trans (L := L) (fun _ _ _ h₁ h₂ => hL.trans h₁ h₂) hR _ _ _⟩

theorem sbisim_equivalence (hL : Equivalence L) :
    Equivalence (sbisim L : Rel (CTree E C X) (CTree E C X)) :=
  sb_chain_equivalence hL (gfp_chain _)

@[refl]
theorem sbisim_refl (t : CTree E C X) : t ~ t := (sbisim_equivalence ⟨fun _ => rfl, .symm, .trans⟩).refl t
@[symm]
theorem sbisim_symm {t u : CTree E C X} (h : t ~ u) : u ~ t :=
  (sbisim_equivalence ⟨fun _ => rfl, .symm, .trans⟩).symm h
theorem sbisim_trans {t u v : CTree E C X} (h₁ : t ~ u) (h₂ : u ~ v) : t ~ v :=
  (sbisim_equivalence ⟨fun _ => rfl, .symm, .trans⟩).trans h₁ h₂

/-- Lets `calc` chain `~` and `grw` rewrite inside it. -/
instance : IsTrans (CTree E C X) (sbisim Eq) := ⟨fun _ _ _ => sbisim_trans⟩

/-- Trees with the same transitions are bisimilar. -/
theorem sbisim_of_trans_iff {t u : CTree E C X} (h : ∀ l t', trans l t t' ↔ trans l u t') :
    t ~ u :=
  sbisim_unfold.2 ⟨fun l t' ht => ⟨l, t', (h l t').1 ht, sbisim_refl t', rfl⟩,
    fun l t' ht => ⟨l, t', (h l t').2 ht, sbisim_refl t', rfl⟩⟩

theorem isStuck_sbisim {t u : CTree E C X} (h : sbisim L t u) (hu : isStuck u) : isStuck t :=
  fun l t' ht => let ⟨_, _, h', _⟩ := (sbisim_unfold.1 h).1 l t' ht; hu _ _ h'

end Homogeneous

/-- Exact observations agree on every transition and its residual. -/
theorem sbisim_of_head_eq {t u : CTree E C X} (h : t.head = u.head) : t ~ u :=
  sbisim_of_trans_iff fun _ _ => trans_iff_of_head_eq h

/-- Expose a known head without inferring the residuals through `head`. -/
theorem sbisim_of_head {t : CTree E C X} {o} (h : t.head = o) : t ~ o.toTree :=
  sbisim_of_head_eq (h.trans (head_toTree o).symm)

/-- Match one layer of constructors, using `R` only at their children. -/
inductive CTreeF.Matches (R : Rel (CTree E C X) (CTree E C X)) :
    CTreeF E C X (CTree E C X) → CTreeF E C X (CTree E C X) → Prop
  | ret (x : X) : Matches R (.ret x) (.ret x)
  | stuck : Matches R .stuck .stuck
  | step {a b} : R a b → Matches R (.step a) (.step b)
  | guard {a b} : R a b → Matches R (.guard a) (.guard b)
  | vis (e : E.I) {k k' : E.O e → CTree E C X} :
      (∀ x, R (k x) (k' x)) → Matches R (.vis e k) (.vis e k')
  | br (c : C.I) {k k' : C.O c → CTree E C X} :
      (∀ x, R (k x) (k' x)) → Matches R (.br c k) (.br c k')

private theorem CTreeF.Matches.swap {R : Rel (CTree E C X) (CTree E C X)} {o p}
    (h : CTreeF.Matches R o p) : CTreeF.Matches (flip R) p o := by
  cases h <;> constructor <;> assumption

private theorem matches_trans {R S : Rel (CTree E C X) (CTree E C X)}
    (heads : ∀ a b, R a b → CTreeF.Matches R a.head b.head)
    (child : ∀ a b, R a b → S a b) (done : S .stuck .stuck)
    {l o p v} (ht : HeadStep l o v) (hp : CTreeF.Matches R o p) :
    ∃ w, HeadStep l p w ∧ S v w := by
  induction ht using HeadStep.induct generalizing p with
  | br x _ ih =>
    cases hp with
    | br _ hk =>
      obtain ⟨w, hw, hr⟩ := ih (heads _ _ (hk x))
      exact ⟨w, .br x hw, hr⟩
  | guard _ ih =>
    cases hp with
    | guard h =>
      obtain ⟨w, hw, hr⟩ := ih (heads _ _ h)
      exact ⟨w, .guard hw, hr⟩
  | step => cases hp with | step h => exact ⟨_, .step, child _ _ h⟩
  | obs x => cases hp with | vis _ hk => exact ⟨_, .obs x, child _ _ (hk x)⟩
  | val => cases hp; exact ⟨_, .val, done⟩

/-- Matching constructors through every finite silent prefix suffices for strong bisimulation. -/
theorem sbisim_of_matching_heads (R : Rel (CTree E C X) (CTree E C X))
    (heads : ∀ a b, R a b → CTreeF.Matches R a.head b.head) : ∀ a b, R a b → a ~ b := by
  coinduction S hS ih
  intro a b h
  have done : S .stuck .stuck := sb_chain_refl (fun _ => rfl) hS _
  constructor
  · intro l v ht
    obtain ⟨w, hw, hr⟩ := matches_trans heads ih done (trans_iff_headStep.1 ht) (heads a b h)
    exact ⟨l, w, trans_iff_headStep.2 hw, hr, rfl⟩
  · intro l w hu
    obtain ⟨v, hv, hr⟩ := matches_trans (R := flip R) (S := flip S)
      (fun a b h => (heads b a h).swap) (fun a b h => ih b a h) done
      (trans_iff_headStep.1 hu) (heads a b h).swap
    exact ⟨l, v, trans_iff_headStep.2 hv, hr, rfl⟩

/-- One step of the `bind` game with equal labels. -/
theorem ss_bind_step {S : Rel (CTree E C X) (CTree E D X)}
    {R : Rel (CTree E C X') (CTree E D Y')} {t : CTree E C X} {u : CTree E D X}
    {k : X → CTree E C X'} {k' : X → CTree E D Y'} (htu : ss Eq S t u)
    (hcont : ∀ a b, S a b → R (a >>= k) (b >>= k'))
    (hk : ∀ x, ss Eq R (k x) (k' x)) : ss Eq R (t >>= k) (u >>= k') := by
  intro l v hv
  rcases trans_bind_inv hv with ⟨hl, a, ha, rfl⟩ | ⟨x, hx, hv⟩
  · obtain ⟨_, b, hb, hab, rfl⟩ := htu l a ha
    exact ⟨l, b >>= k', trans_bind_l hl hb, hcont a b hab, rfl⟩
  · obtain ⟨_, b, hb, _, rfl⟩ := htu _ _ hx
    cases trans_val_inv hb
    obtain ⟨_, w, hw, hvw, rfl⟩ := hk x l v hv
    exact ⟨l, w, trans_bind_r hb hw, hvw, rfl⟩

/-- Chain elements are closed under binding bisimilar prefixes to related continuations. -/
theorem sb_chain_bind_eq {R : Rel (CTree E C Y) (CTree E D Y)} (hR : Chain (sb Eq) R)
    {t₁ : CTree E C X} {t₂ : CTree E D X} {k₁ : X → CTree E C Y} {k₂ : X → CTree E D Y}
    (h : t₁ ~ t₂) (hk : ∀ x, R (k₁ x) (k₂ x)) : R (t₁ >>= k₁) (t₂ >>= k₂) := by
  refine tower (P := fun R : Rel (CTree E C Y) (CTree E D Y) =>
    ∀ (t : CTree E C X) (u : CTree E D X) (k : X → CTree E C Y) (k' : X → CTree E D Y),
      t ~ u → (∀ x, R (k x) (k' x)) → R (t >>= k) (u >>= k')) ?_ ?_ R hR t₁ t₂ k₁ k₂ h hk
  · intro T hT t u k k' h hk
    exact Rel.sInf_apply.2 fun S hS =>
      hT S hS t u k k' h fun x => Rel.sInf_apply.1 (hk x) S hS
  · intro S hS ih t u k k' h hk
    have hcont a b (hab : a ~ b) := ih a b k k' hab fun x => b_chain hS _ _ (hk x)
    obtain ⟨hf, hr⟩ := sbisim_unfold.1 h
    have he : flip (@Eq (Label.{u,v} E)) = Eq := Std.Symm.flip_eq
    refine ⟨ss_bind_step hf hcont (fun x => (hk x).1), ?_⟩
    rw [he] at hr ⊢
    exact ss_bind_step hr (fun a b hab => hcont b a hab) fun x => by
      simpa only [he] using (hk x).2

theorem sb_clo_bind_eq {R : Rel (CTree E C Y) (CTree E C Y)} (hR : Chain (sb Eq) R)
    {t₁ t₂ : CTree E C X} {k₁ k₂ : X → CTree E C Y} (h₁ : t₁ ~ t₂) (h₂ : ∀ x, R (k₁ x) (k₂ x)) :
    R (t₁ >>= k₁) (t₂ >>= k₂) :=
  sb_chain_bind_eq hR h₁ h₂

theorem sbisim_clo_bind_eq {t₁ : CTree E C X} {t₂ : CTree E D X} {k₁ : X → CTree E C X'}
    {k₂ : X → CTree E D X'} (h₁ : t₁ ~ t₂) (h₂ : ∀ x, k₁ x ~ k₂ x) : t₁ >>= k₁ ~ t₂ >>= k₂ :=
  sb_chain_bind_eq (R := sbisim Eq) (gfp_chain _) h₁ h₂

theorem sbisim_bind_eq (t : CTree E C X) {k₁ k₂ : X → CTree E C X'} (h : ∀ x, k₁ x ~ k₂ x) :
    t >>= k₁ ~ t >>= k₂ :=
  sbisim_clo_bind_eq (sbisim_refl t) h

theorem vis_chain_gen {L : Label.{u,v} E → Label.{u,v} F → Prop}
    {R : Rel (CTree E C X) (CTree F D Y)}
    (hR : Chain (sb L) R) (e : E.I) (e' : F.I) (k : E.O e → CTree E C X)
    (k' : F.O e' → CTree F D Y) (right : E.O e → F.O e') (left : F.O e' → E.O e)
    (h₁ : ∀ x, L (.obs e x) (.obs e' (right x))) (h₂ : ∀ y, L (.obs e (left y)) (.obs e' y))
    (h₃ : ∀ x, R (k x) (k' (right x))) (h₄ : ∀ y, R (k (left y)) (k' y)) :
    R (.vis e k) (.vis e' k') :=
  b_chain hR _ _
    ⟨fun _ _ ht => by
      obtain ⟨x, rfl, rfl⟩ := trans_vis_inv ht
      exact ⟨_, _, trans_vis (right x) k', h₃ x, h₁ x⟩,
     fun _ _ hu => by
      obtain ⟨y, rfl, rfl⟩ := trans_vis_inv hu
      exact ⟨_, _, trans_vis (left y) k, h₄ y, h₂ y⟩⟩

theorem vis_chain {R : Rel (CTree E C X) (CTree E C X)} (hR : Chain (sb Eq) R) (e : E.I)
    {k k' : E.O e → CTree E C X} (h : ∀ x, R (k x) (k' x)) : R (.vis e k) (.vis e k') :=
  vis_chain_gen hR e e k k' id id (fun _ => rfl) (fun _ => rfl) h h

/-! ## Proof rules for `sbisim` -/

section ProofRules
variable {L : Label.{u,v} E → Label.{u,v} F → Prop} {R : Rel (CTree E C X) (CTree F D Y)}

theorem step_sb_ret_gen {x : X} {y : Y} (hR : R .stuck .stuck) (hL : L (.val x) (.val y)) :
    sb L R (pure x) (pure y) :=
  ⟨fun _ _ ht => by
    obtain ⟨rfl, rfl⟩ := trans_ret_inv ht
    exact ⟨_, _, trans_ret y, hR, hL⟩,
   fun _ _ hu => by
    obtain ⟨rfl, rfl⟩ := trans_ret_inv hu
    exact ⟨_, _, trans_ret x, hR, hL⟩⟩

theorem step_sb_ret {x : X} {y : Y} (hR : Chain (sb L) R) (hL : L (.val x) (.val y)) :
    sb L R (pure x) (pure y) :=
  step_sb_ret_gen (b_chain hR _ _ (isStuck_sb stuck_isStuck stuck_isStuck)) hL

theorem sbisim_ret {x : X} {y : Y} (hL : L (.val x) (.val y)) :
    sbisim L (pure x : CTree E C X) (pure y : CTree F D Y) :=
  sbisim_unfold.2 (step_sb_ret (gfp_chain _) hL)

theorem step_sb_vis_gen (e : E.I) (f : F.I) (k : E.O e → CTree E C X) (k' : F.O f → CTree F D Y)
    (h₁ : ∀ x, ∃ y, R (k x) (k' y) ∧ L (.obs e x) (.obs f y))
    (h₂ : ∀ y, ∃ x, R (k x) (k' y) ∧ L (.obs e x) (.obs f y)) :
    sb L R (.vis e k) (.vis f k') :=
  ⟨fun _ _ ht => by
    obtain ⟨x, rfl, rfl⟩ := trans_vis_inv ht
    obtain ⟨y, h, hl⟩ := h₁ x
    exact ⟨_, _, trans_vis y k', h, hl⟩,
   fun _ _ hu => by
    obtain ⟨y, rfl, rfl⟩ := trans_vis_inv hu
    obtain ⟨x, h, hl⟩ := h₂ y
    exact ⟨_, _, trans_vis x k, h, hl⟩⟩

theorem sbisim_vis (e : E.I) (f : F.I) (k : E.O e → CTree E C X) (k' : F.O f → CTree F D Y)
    (h₁ : ∀ x, ∃ y, sbisim L (k x) (k' y) ∧ L (.obs e x) (.obs f y))
    (h₂ : ∀ y, ∃ x, sbisim L (k x) (k' y) ∧ L (.obs e x) (.obs f y)) :
    sbisim L (.vis e k) (.vis f k') :=
  sbisim_unfold.2 (step_sb_vis_gen e f k k' h₁ h₂)

/-- The Rocq version takes `e : E X'`, `f : F X'` with a common answer type; here both sides use
the same event. -/
theorem step_sb_vis_id_gen {L : Label.{u,v} E → Label.{u,v} E → Prop}
    {R : Rel (CTree E C X) (CTree E D Y)}
    (e : E.I) (k : E.O e → CTree E C X) (k' : E.O e → CTree E D Y)
    (h : ∀ x, R (k x) (k' x) ∧ L (.obs e x) (.obs e x)) : sb L R (.vis e k) (.vis e k') :=
  step_sb_vis_gen e e k k' (fun x => ⟨x, h x⟩) (fun x => ⟨x, h x⟩)

theorem sbisim_vis_id {L : Label.{u,v} E → Label.{u,v} E → Prop} (e : E.I)
    (k : E.O e → CTree E C X) (k' : E.O e → CTree E D Y)
    (h : ∀ x, sbisim L (k x) (k' x) ∧ L (.obs e x) (.obs e x)) :
    sbisim L (.vis e k) (.vis e k') :=
  sbisim_unfold.2 (step_sb_vis_id_gen e k k' h)

/-! Guard -/

section Guard
variable {t : CTree E C X} {u : CTree F D Y}

theorem step_sb_guard_l_gen (h : sb L R t u) : sb L R (.guard t) u :=
  ⟨fun l t' ht => h.1 l t' (trans_guard_inv ht),
   fun l u' hu => let ⟨l', t', h₁, h₂, h₃⟩ := h.2 l u' hu; ⟨l', t', trans_guard h₁, h₂, h₃⟩⟩

theorem step_sb_guard_r_gen (h : sb L R t u) : sb L R t (.guard u) :=
  ⟨fun l t' ht => let ⟨l', u', h₁, h₂, h₃⟩ := h.1 l t' ht; ⟨l', u', trans_guard h₁, h₂, h₃⟩,
   fun l u' hu => h.2 l u' (trans_guard_inv hu)⟩

theorem step_sb_guard_gen (h : sb L R t u) : sb L R (.guard t) (.guard u) :=
  step_sb_guard_l_gen (step_sb_guard_r_gen h)

theorem sbisim_guard (h : sbisim L t u) : sbisim L (.guard t) (.guard u) :=
  sbisim_unfold.2 (step_sb_guard_gen (sbisim_unfold.1 h))

theorem sbisim_guard_l (h : sbisim L t u) : sbisim L (.guard t) u :=
  sbisim_unfold.2 (step_sb_guard_l_gen (sbisim_unfold.1 h))

theorem sbisim_guard_r (h : sbisim L t u) : sbisim L t (.guard u) :=
  sbisim_unfold.2 (step_sb_guard_r_gen (sbisim_unfold.1 h))

end Guard

/-! Br -/

theorem step_sb_br_gen (c : C.I) (d : D.I) (k : C.O c → CTree E C X) (k' : D.O d → CTree F D Y)
    (h₁ : ∀ x, ∃ y, sb L R (k x) (k' y)) (h₂ : ∀ y, ∃ x, sb L R (k x) (k' y)) :
    sb L R (.br c k) (.br d k') :=
  ⟨fun l t' ht =>
    let ⟨x, ht⟩ := trans_br_inv ht
    let ⟨y, h⟩ := h₁ x
    let ⟨l', u', h₁, h₂, h₃⟩ := h.1 l t' ht
    ⟨l', u', trans_br y h₁, h₂, h₃⟩,
   fun l u' hu =>
    let ⟨y, hu⟩ := trans_br_inv hu
    let ⟨x, h⟩ := h₂ y
    let ⟨l', t', h₁, h₂, h₃⟩ := h.2 l u' hu
    ⟨l', t', trans_br x h₁, h₂, h₃⟩⟩

/-- The Rocq version takes `c : C X'`, `d : D X'` with a common arity; here both sides branch on
the same `c`. -/
theorem step_sb_br_id_gen {R : Rel (CTree E C X) (CTree F C Y)} (c : C.I)
    (k : C.O c → CTree E C X) (k' : C.O c → CTree F C Y) (h : ∀ x, sb L R (k x) (k' x)) :
    sb L R (.br c k) (.br c k') :=
  step_sb_br_gen c c k k' (fun x => ⟨x, h x⟩) (fun x => ⟨x, h x⟩)

theorem step_sb_br_l_gen (c : C.I) (k : C.O c → CTree E C X) (u : CTree F D Y) (x : C.O c)
    (h : ∀ x, sb L R (k x) u) : sb L R (.br c k) u :=
  ⟨fun l t' ht => let ⟨n, ht⟩ := trans_br_inv ht; (h n).1 l t' ht,
   fun l u' hu => let ⟨l', t', h₁, h₂, h₃⟩ := (h x).2 l u' hu; ⟨l', t', trans_br x h₁, h₂, h₃⟩⟩

theorem step_sb_br_r_gen (d : D.I) (t : CTree E C X) (k : D.O d → CTree F D Y) (y : D.O d)
    (h : ∀ y, sb L R t (k y)) : sb L R t (.br d k) :=
  ⟨fun l t' ht => let ⟨l', u', h₁, h₂, h₃⟩ := (h y).1 l t' ht; ⟨l', u', trans_br y h₁, h₂, h₃⟩,
   fun l u' hu => let ⟨n, hu⟩ := trans_br_inv hu; (h n).2 l u' hu⟩

theorem sbisim_br (c : C.I) (d : D.I) (k : C.O c → CTree E C X) (k' : D.O d → CTree F D Y)
    (h₁ : ∀ x, ∃ y, sbisim L (k x) (k' y)) (h₂ : ∀ y, ∃ x, sbisim L (k x) (k' y)) :
    sbisim L (.br c k) (.br d k') :=
  sbisim_unfold.2 <| step_sb_br_gen c d k k'
    (fun x => let ⟨y, h⟩ := h₁ x; ⟨y, sbisim_unfold.1 h⟩)
    (fun y => let ⟨x, h⟩ := h₂ y; ⟨x, sbisim_unfold.1 h⟩)

theorem sbisim_br_id (c : C.I) (k : C.O c → CTree E C X) (k' : C.O c → CTree F C Y)
    (h : ∀ x, sbisim L (k x) (k' x)) : sbisim L (.br c k) (.br c k') :=
  sbisim_unfold.2 (step_sb_br_id_gen c k k' fun x => sbisim_unfold.1 (h x))

theorem sbisim_br_l (c : C.I) (k : C.O c → CTree E C X) (u : CTree F D Y) (x : C.O c)
    (h : ∀ x, sbisim L (k x) u) : sbisim L (.br c k) u :=
  sbisim_unfold.2 (step_sb_br_l_gen c k u x fun x => sbisim_unfold.1 (h x))

theorem sbisim_br_r (d : D.I) (t : CTree E C X) (k : D.O d → CTree F D Y) (y : D.O d)
    (h : ∀ y, sbisim L t (k y)) : sbisim L t (.br d k) :=
  sbisim_unfold.2 (step_sb_br_r_gen d t k y fun y => sbisim_unfold.1 (h y))

/-! Step -/

theorem step_sb_step_gen {t : CTree E C X} {u : CTree F D Y} (hL : L .tau .tau) (h : R t u) :
    sb L R (.step t) (.step u) :=
  ⟨fun _ _ ht => by
    obtain ⟨rfl, rfl⟩ := trans_step_inv ht
    exact ⟨_, _, trans_step u, h, hL⟩,
   fun _ _ hu => by
    obtain ⟨rfl, rfl⟩ := trans_step_inv hu
    exact ⟨_, _, trans_step t, h, hL⟩⟩

theorem sbisim_step {t : CTree E C X} {u : CTree F D Y} (hL : L .tau .tau) (h : sbisim L t u) :
    sbisim L (.step t) (.step u) :=
  sbisim_unfold.2 (step_sb_step_gen hL h)

/-! BrS -/

theorem step_sb_brS_gen (c : C.I) (d : D.I) (k : C.O c → CTree E C X) (k' : D.O d → CTree F D Y)
    (hL : L .tau .tau) (h₁ : ∀ x, ∃ y, R (k x) (k' y)) (h₂ : ∀ y, ∃ x, R (k x) (k' y)) :
    sb L R (.brS c k) (.brS d k') :=
  step_sb_br_gen c d _ _ (fun x => let ⟨y, h⟩ := h₁ x; ⟨y, step_sb_step_gen hL h⟩)
    (fun y => let ⟨x, h⟩ := h₂ y; ⟨x, step_sb_step_gen hL h⟩)

theorem step_sb_brS_id_gen {R : Rel (CTree E C X) (CTree F C Y)} (c : C.I)
    (k : C.O c → CTree E C X) (k' : C.O c → CTree F C Y) (hL : L .tau .tau)
    (h : ∀ x, R (k x) (k' x)) : sb L R (.brS c k) (.brS c k') :=
  step_sb_br_id_gen c _ _ fun x => step_sb_step_gen hL (h x)

theorem sbisim_brS (c : C.I) (d : D.I) (k : C.O c → CTree E C X) (k' : D.O d → CTree F D Y)
    (hL : L .tau .tau) (h₁ : ∀ x, ∃ y, sbisim L (k x) (k' y))
    (h₂ : ∀ y, ∃ x, sbisim L (k x) (k' y)) : sbisim L (.brS c k) (.brS d k') :=
  sbisim_unfold.2 (step_sb_brS_gen c d k k' hL h₁ h₂)

theorem sbisim_brS_id (c : C.I) (k : C.O c → CTree E C X) (k' : C.O c → CTree F C Y)
    (hL : L .tau .tau) (h : ∀ x, sbisim L (k x) (k' x)) : sbisim L (.brS c k) (.brS c k') :=
  sbisim_unfold.2 (step_sb_brS_id_gen c k k' hL h)

end ProofRules

/-! ## Proof system for `~` -/

section SbProofSystem

theorem sb_ret {x y : X} (h : x = y) : (pure x : CTree E C X) ~ (pure y : CTree E C X) :=
  sbisim_ret (by subst h; rfl)

@[gcongr]
theorem sb_vis (e : E.I) {k k' : E.O e → CTree E C Y} (h : ∀ x, k x ~ k' x) :
    CTree.vis e k ~ .vis e k' :=
  vis_chain (gfp_chain _) e h

/-- Invisible guards can be stripped out, visible steps cannot. -/
theorem sb_guard (t : CTree E C X) : CTree.guard t ~ t := sbisim_guard_l (sbisim_refl t)

theorem sb_guard_l {t u : CTree E C X} (h : t ~ u) : CTree.guard t ~ u := sbisim_guard_l h
theorem sb_guard_r {t u : CTree E C X} (h : t ~ u) : t ~ CTree.guard u := sbisim_guard_r h
@[gcongr]
theorem sb_guard_lr {t u : CTree E C X} (h : t ~ u) : CTree.guard t ~ .guard u := sbisim_guard h
@[gcongr]
theorem sb_step {t u : CTree E C X} (h : t ~ u) : CTree.step t ~ .step u := sbisim_step rfl h

theorem sb_br (ci cj : C.I) (k : C.O ci → CTree E C X) (k' : C.O cj → CTree E C X)
    (h₁ : ∀ x, ∃ y, k x ~ k' y) (h₂ : ∀ y, ∃ x, k x ~ k' y) : CTree.br ci k ~ .br cj k' :=
  sbisim_br ci cj k k' h₁ h₂

@[gcongr]
theorem sb_br_id (c : C.I) (k k' : C.O c → CTree E C X) (h : ∀ x, k x ~ k' x) :
    CTree.br c k ~ .br c k' :=
  sbisim_br_id c k k' h

theorem sb_br_l (c : C.I) (y : C.O c) (k : C.O c → CTree E C X) (t : CTree E C X)
    (h : ∀ x, k x ~ t) : CTree.br c k ~ t :=
  sbisim_br_l c k t y h

theorem sb_brS (ci cj : C.I) (k : C.O ci → CTree E C X) (k' : C.O cj → CTree E C X)
    (h₁ : ∀ x, ∃ y, k x ~ k' y) (h₂ : ∀ y, ∃ x, k x ~ k' y) : CTree.brS ci k ~ .brS cj k' :=
  sbisim_brS ci cj k k' rfl h₁ h₂

@[gcongr]
theorem sb_brS_id (c : C.I) (k k' : C.O c → CTree E C X) (h : ∀ x, k x ~ k' x) :
    CTree.brS c k ~ .brS c k' :=
  sbisim_brS_id c k k' rfl h

@[gcongr] theorem sb_br' {B₁ : Effect.{u}} [B₁ -< C] (c : B₁.I) {k k' : B₁.O c → CTree E C X}
    (h : ∀ x, k x ~ k' x) : CTree.br' c k ~ .br' c k' := sb_br_id _ _ _ fun _ => h _

@[gcongr] theorem sb_br2 [B2 -< C] {t t' u u' : CTree E C X} (ht : t ~ t') (hu : u ~ u') :
    CTree.br2 t u ~ .br2 t' u' := sb_br' _ fun b => by split <;> assumption

@[gcongr] theorem sb_brn [Bn -< C] {n : Nat} {k k' : Fin n → CTree E C X} (h : ∀ i, k i ~ k' i) :
    CTree.brn n k ~ .brn n k' := sb_br' _ fun _ => h _

/-- The `gcongr` form of `sbisim_clo_bind_eq`: both trees share their branch effect. -/
@[gcongr] theorem sb_bind {t₁ t₂ : CTree E C X} {k₁ k₂ : X → CTree E C Y} (h₁ : t₁ ~ t₂)
    (h₂ : ∀ x, k₁ x ~ k₂ x) : t₁ >>= k₁ ~ t₂ >>= k₂ := sbisim_clo_bind_eq h₁ h₂

theorem sb_forever_unfold (k : X → CTree E C X) (i : X) :
    CTree.forever k i ~ k i >>= fun j => .guard (.forever k j) :=
  sbisim_of_head_eq (head_forever k i)

theorem sbisim_iter_unfold {I : Type (max u v)} {i : I} {s : I → CTree E C (I ⊕ X)} :
    CTree.iter i s ~ s i >>= CTree.iterK s := sbisim_of_head_eq (head_iter i s)

open CTree in
/-- Flattening nested iteration preserves strong bisimulation, with no restriction on `k`. -/
theorem sbisim_iter_codiagonal {I : Type (max u v)} (k : I → CTree E C (I ⊕ (I ⊕ X))) (i : I) :
    (iter i fun j => iter j k) ~ (iter i fun j => Sum.elim Sum.inl id <$> k j) := by
  let inner := fun j => iter j k
  let merge : I ⊕ (I ⊕ X) → I ⊕ X := Sum.elim Sum.inl id
  let flat := fun j => merge <$> k j
  let nestedK := fun z => iterK k z >>= iterK inner
  let flatK := iterK flat ∘ merge
  have resume (j : I) : (inner j >>= iterK inner).head = (k j >>= nestedK).head := calc
    _ = ((k j >>= iterK k) >>= iterK inner).head := by
      simp only [head_bind, inner, head_iter]
    _ = _ := by rw [bind_assoc]
  have enter (j : I) := (head_iter j inner).trans (resume j)
  have single (j : I) : (iter j flat).head = (k j >>= flatK).head :=
    (head_iter j flat).trans (congrArg head (bind_map merge (k j) (iterK flat)))
  -- The residual body is shared; either kind of back edge returns to this relation.
  let S (a b : CTree E C X) := ∃ v : CTree E C (I ⊕ (I ⊕ X)),
    a.head = (v >>= nestedK).head ∧ b.head = (v >>= flatK).head
  refine sbisim_of_matching_heads S ?_ _ _ ⟨k i, enter i, single i⟩
  rintro a b ⟨v, ha, hb⟩
  rw [ha, hb, head_bind, head_bind]
  cases v.head with
  | ret z =>
    rcases z with j | j | x
    · exact .guard ⟨k j, resume j, single j⟩
    · exact .guard ⟨k j, enter j, single j⟩
    · exact .ret x
  | stuck => exact .stuck
  | step t => exact .step ⟨t, rfl, rfl⟩
  | guard t => exact .guard ⟨t, rfl, rfl⟩
  | vis e h => exact .vis e fun x => ⟨h x, rfl, rfl⟩
  | br c h => exact .br c fun x => ⟨h x, rfl, rfl⟩

theorem sbisim_spin_unfold : (CTree.spin : CTree E C X) ~ (CTree.guard .spin : CTree E C X) :=
  sbisim_of_head_eq rfl

end SbProofSystem

/-! ## Sanity checks and inversions -/

section WithParams

theorem sbisim_spinS_gen_nonempty (c c' : C.I) (x : C.O c) (y : C.O c') :
    (CTree.spinS_gen c : CTree E C X) ~ (.spinS_gen c' : CTree E C X) := by
  coinduction R hR ih
  have hg := sbisim_clos_sb hR _ _ _ _ (sb_guard _) ih (sbisim_symm (sb_guard _))
  apply sbisim_clos_sb (.step hR) _ _ _ _ (sbisim_of_head (head_spinS_gen c)) ?_
    (sbisim_symm (sbisim_of_head (head_spinS_gen c')))
  exact step_sb_brS_gen (R := R) (L := Eq) c c'
    (fun _ => .guard (.spinS_gen c)) (fun _ => .guard (.spinS_gen c'))
    rfl (fun _ => ⟨y, hg⟩) fun _ => ⟨x, hg⟩

theorem spin_gen_bisim (c c' : C.I) :
    (CTree.spin_gen c : CTree E C X) ~ (.spin_gen c' : CTree E C X) :=
  sbisim_unfold.2 (isStuck_sb (spin_gen_isStuck c) (spin_gen_isStuck c'))

section Br2
variable [B2 -< C] [LawfulSubeffect B2 C] {l : Label.{u,v} E} {t u v t' : CTree E C X}

theorem trans_br2_iff : trans l (CTree.br2 t u) t' ↔ trans l t t' ∨ trans l u t' :=
  ⟨trans_br2_inv, fun h => h.elim trans_br2_l trans_br2_r⟩

theorem trans_brS2_iff : trans l (CTree.brS2 t u) t' ↔ l = .tau ∧ (t' = t ∨ t' = u) :=
  ⟨trans_brS2_inv, by rintro ⟨rfl, rfl | rfl⟩; exact trans_brS2_l; exact trans_brS2_r⟩

/-! `br2` is associative, commutative, idempotent, merges into ternary choice, and admits stuck units. -/

theorem br2_assoc (t u v : CTree E C X) : CTree.br2 (.br2 t u) v ~ .br2 t (.br2 u v) :=
  sbisim_of_trans_iff fun _ _ => by simp only [trans_br2_iff, or_assoc]

theorem br2_commut (t u : CTree E C X) : CTree.br2 t u ~ .br2 u t :=
  sbisim_of_trans_iff fun _ _ => by simp only [trans_br2_iff, or_comm]

theorem br2_idem (t : CTree E C X) : CTree.br2 t t ~ t :=
  sbisim_of_trans_iff fun _ _ => by simp only [trans_br2_iff, or_self]

theorem br2_merge [B3 -< C] [LawfulSubeffect B3 C] (t u v : CTree E C X) :
    CTree.br2 (.br2 t u) v ~ .br' (B₁ := B3) ⟨⟩ (fun n : ULift (Fin 3) =>
      match n.down.val with | 0 => t | 1 => u | _ => v) :=
  sbisim_of_trans_iff fun _ _ => by
    simp only [trans_br2_iff, or_assoc]
    constructor
    · rintro (h | h | h)
      · exact trans_br' (B₁ := B3) (.up 0) h
      · exact trans_br' (B₁ := B3) (.up 1) h
      · exact trans_br' (B₁ := B3) (.up 2) h
    · intro h
      obtain ⟨⟨⟨_ | _ | _, _⟩⟩, h⟩ := trans_br'_inv h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)

theorem br2_isStuck (h : isStuck u) (v : CTree E C X) : CTree.br2 u v ~ v :=
  sbisim_of_trans_iff fun _ _ => by
    rw [trans_br2_iff]; exact ⟨(·.resolve_left (h _ _)), .inr⟩

theorem br2_stuck_l (t : CTree E C X) : CTree.br2 .stuck t ~ t := br2_isStuck stuck_isStuck t
theorem br2_stuck_r (t : CTree E C X) : CTree.br2 t .stuck ~ t :=
  sbisim_trans (br2_commut _ _) (br2_stuck_l t)
theorem br2_spin_l (t : CTree E C X) : CTree.br2 .spin t ~ t := br2_isStuck spin_isStuck t
theorem br2_spin_r (t : CTree E C X) : CTree.br2 t .spin ~ t :=
  sbisim_trans (br2_commut _ _) (br2_spin_l t)

/-! `brS2` is commutative and "almost" idempotent. -/

theorem brS2_commut (t u : CTree E C X) : CTree.brS2 t u ~ .brS2 u t :=
  sbisim_of_trans_iff fun _ _ => by simp only [trans_brS2_iff, or_comm]

theorem brS2_idem (t : CTree E C X) : CTree.brS2 t t ~ .step t :=
  sbisim_of_trans_iff fun _ _ => by
    rw [trans_brS2_iff, or_self]
    exact ⟨fun ⟨h₁, h₂⟩ => h₁ ▸ h₂ ▸ trans_step t, fun h => (trans_step_inv h).symm⟩

end Br2

theorem sbisim_ret_inv {r₁ r₂ : X} (h : (pure r₁ : CTree E C X) ~ (pure r₂ : CTree E C X)) :
    r₁ = r₂ := by
  obtain ⟨_, _, ht, -, rfl⟩ := (sbisim_unfold.1 h).1 _ _ (trans_ret r₁)
  exact val_eq_inv (trans_ret_inv ht).2

/-- Rocq `sbisim_vis_invT` concludes equality of the answer types; in Lean the events themselves
are equal. Needs an answer to the left event to take a step. -/
theorem sbisim_vis_invT {e₁ e₂ : E.I} {k₁ : E.O e₁ → CTree E C X} {k₂ : E.O e₂ → CTree E C X}
    (x : E.O e₁) (h : CTree.vis e₁ k₁ ~ .vis e₂ k₂) : e₁ = e₂ := by
  obtain ⟨_, _, ht, -, rfl⟩ := (sbisim_unfold.1 h).1 _ _ (trans_vis x k₁)
  obtain ⟨_, -, hl⟩ := trans_vis_inv ht
  exact (obs_eq_inv hl).1

theorem sbisim_vis_inv {e : E.I} {k₁ k₂ : E.O e → CTree E C X} (h : CTree.vis e k₁ ~ .vis e k₂) :
    ∀ x, k₁ x ~ k₂ x := by
  intro x
  obtain ⟨_, _, ht, hs, rfl⟩ := (sbisim_unfold.1 h).1 _ _ (trans_vis x k₁)
  obtain ⟨y, rfl, hl⟩ := trans_vis_inv ht
  cases eq_of_heq (obs_eq_inv hl).2
  exact hs

theorem sbisim_brS_inv {c₁ c₂ : C.I} {k₁ : C.O c₁ → CTree E C X} {k₂ : C.O c₂ → CTree E C X}
    (h : CTree.brS c₁ k₁ ~ .brS c₂ k₂) :
    (∀ i₁, ∃ i₂, k₁ i₁ ~ k₂ i₂) ∧ (∀ i₂, ∃ i₁, k₁ i₁ ~ k₂ i₂) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · obtain ⟨_, _, ht, hs, -⟩ := (sbisim_unfold.1 h).1 _ _ (trans_brS k₁ i)
    obtain ⟨n, rfl, -⟩ := trans_brS_inv ht
    exact ⟨n, hs⟩
  · obtain ⟨_, _, ht, hs, -⟩ := (sbisim_unfold.1 h).2 _ _ (trans_brS k₂ i)
    obtain ⟨n, rfl, -⟩ := trans_brS_inv ht
    exact ⟨n, hs⟩

/-- Head constructors that can never be bisimilar. `vis e k ~ stuck` holds when `e` has no
answers, so that case requires an inhabitant. -/
def areBisimIncompat (t u : CTree E C X) : Prop :=
  ∀ a, Exposes t a → ∀ b, Exposes u b →
    match a, b with
    | .br .., _ | _, .br .. | .guard _, _ | _, .guard _ => False
    | .ret _, .ret _ | .vis .., .vis .. | .step _, .step _ | .stuck, .stuck => False
    | .vis e _, .stuck | .stuck, .vis e _ => Nonempty (E.O e)
    | _, _ => True

theorem sbisim_trans_l {l : Label.{u,v} E} {t t' u : CTree E C X} (h : t ~ u)
    (ht : trans l t t') : ∃ u', trans l u u' :=
  let ⟨_, u', hu, _, hl⟩ := (sbisim_unfold.1 h).1 l t' ht; ⟨u', hl ▸ hu⟩

theorem sbisim_trans_r {l : Label.{u,v} E} {t u u' : CTree E C X} (h : t ~ u)
    (hu : trans l u u') : ∃ t', trans l t t' :=
  let ⟨_, t', ht, _, hl⟩ := (sbisim_unfold.1 h).2 l u' hu; ⟨t', hl ▸ ht⟩

theorem sbisim_absurd {t u : CTree E C X} (hi : areBisimIncompat t u) (h : t ~ u) : False := by
  have hl : ∀ l t', HeadStep l t.head t' → ∃ u', HeadStep l u.head u' :=
    fun _ _ ht => let ⟨v, hv⟩ := sbisim_trans_l h (trans_iff_headStep.2 ht)
                  ⟨v, trans_iff_headStep.1 hv⟩
  have hr : ∀ l u', HeadStep l u.head u' → ∃ t', HeadStep l t.head t' :=
    fun _ _ hu => let ⟨v, hv⟩ := sbisim_trans_r h (trans_iff_headStep.2 hu)
                  ⟨v, trans_iff_headStep.1 hv⟩
  have hi := hi _ (.complete t) _ (.complete u)
  generalize t.head = a at hi hl hr
  generalize u.head = b at hi hl hr
  cases a <;> cases b <;> simp only at hi
  all_goals first
    | (obtain ⟨_, hm⟩ := hl _ _ .val; cases hm)
    | (obtain ⟨_, hm⟩ := hr _ _ .val; cases hm)
    | (obtain ⟨_, hm⟩ := hl _ _ .step; cases hm)
    | (obtain ⟨_, hm⟩ := hr _ _ .step; cases hm)
    | (obtain ⟨x⟩ := hi; obtain ⟨_, hm⟩ := hl _ _ (.obs x); cases hm)
    | (obtain ⟨x⟩ := hi; obtain ⟨_, hm⟩ := hr _ _ (.obs x); cases hm)

theorem sbisim_ret_vis_inv {r : X} {e : E.I} {k : E.O e → CTree E C X}
    (h : (pure r : CTree E C X) ~ .vis e k) : False :=
  sbisim_absurd (by simp [areBisimIncompat, forall_exposes_iff]) h

theorem sbisim_ret_BrS_inv {r : X} {c : C.I} {k : C.O c → CTree E C X}
    (h : (pure r : CTree E C X) ~ .brS c k) : False := by
  obtain ⟨_, h'⟩ := sbisim_trans_l h (trans_ret r)
  obtain ⟨_, -, h''⟩ := trans_brS_inv h'
  cases h''

/-- Needs an inhabitant of the branch arity. -/
theorem sbisim_vis_BrS_inv {e : E.I} {k₁ : E.O e → CTree E C X} {c : C.I}
    {k₂ : C.O c → CTree E C X} (y : C.O c) (h : CTree.vis e k₁ ~ .brS c k₂) : False := by
  obtain ⟨_, h'⟩ := sbisim_trans_r h (trans_brS k₂ y)
  obtain ⟨_, -, hl⟩ := trans_vis_inv h'
  cases hl

/-- Needs an answer to the event. -/
theorem sbisim_vis_BrS_inv' {e : E.I} {k₁ : E.O e → CTree E C X} {c : C.I}
    {k₂ : C.O c → CTree E C X} (x : E.O e) (h : CTree.vis e k₁ ~ .brS c k₂) : False := by
  obtain ⟨_, h'⟩ := sbisim_trans_l h (trans_vis x k₁)
  obtain ⟨_, -, h''⟩ := trans_brS_inv h'
  cases h''

theorem sbisim_ret_Br_inv {r : X} {c : C.I} {k : C.O c → CTree E C X}
    (h : (pure r : CTree E C X) ~ .br c k) : ∃ x, (pure r : CTree E C X) ~ k x := by
  obtain ⟨_, u', hu, hs, rfl⟩ := (sbisim_unfold.1 h).1 _ _ (trans_ret r)
  obtain ⟨x, hu⟩ := trans_br_inv hu
  refine ⟨x, sbisim_unfold.2 ⟨fun _ _ ht => ?_, fun l u'' hu' => ?_⟩⟩
  · obtain ⟨rfl, rfl⟩ := trans_ret_inv ht
    exact ⟨_, u', hu, hs, rfl⟩
  · exact (sbisim_unfold.1 h).2 l u'' (trans_br x hu')

end WithParams

end CTree
