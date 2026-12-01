/- SPDX-License-Identifier: MIT -/
module

public import CTree.Eq.Equ

/-!
# The labelled transition system of choice trees

A tree is *observable* if it is a visible event, a return node, or a `step`. `trans l t u`
descends finitely through unobservable `br`/`guard` nodes until it reaches an observable node,
then steps:
- `ret v` steps to `stuck`, emitting `val v`;
- `vis e k` steps to any `k x`, emitting `obs e x`;
- `step t` steps to `t`, emitting `tau`.
-/

@[expose] public section
universe u v w

namespace CTree
open CTree.FixedPoint
open Event (Effect Subeffect)

/-- Labels of the LTS. `val` labels are not statically typed by the return type: typing them makes
lemmas about `bind` awkward to state. -/
inductive Label (E : Effect.{u}) : Type (max u v + 1)
  | tau
  | obs (e : E.I) (v : E.O e)
  | val {X : Type (max u v)} (v : X)

variable {E B : Effect.{u}} {R X Y : Type (max u v)}

/-- Lifting a tree changes only the universe of its return-value labels. -/
def Label.lift : Label.{u,v} E → Label.{u,max v w} E
  | .tau => .tau
  | .obs e x => .obs e x
  | .val x => .val (ULift.up.{w} x)

inductive IsVal : Label.{u,v} E → Prop
  | val {X : Type (max u v)} (x : X) : IsVal (.val x)

theorem isVal_tau : ¬ IsVal (.tau : Label.{u,v} E) := nofun
theorem isVal_obs {e : E.I} {v : E.O e} : ¬ IsVal (.obs e v : Label.{u,v} E) := nofun

theorem val_eq_invT {x : X} {y : Y} (h : (Label.val x : Label.{u,v} E) = .val y) : X = Y := by
  cases h; rfl
theorem val_eq_inv {x y : X} (h : (Label.val x : Label.{u,v} E) = .val y) : x = y := by
  cases h; rfl
theorem obs_eq_inv {e₁ e₂ : E.I} {v₁ : E.O e₁} {v₂ : E.O e₂}
    (h : (Label.obs e₁ v₁ : Label.{u,v} E) = .obs e₂ v₂) : e₁ = e₂ ∧ HEq v₁ v₂ := by
  cases h; exact ⟨rfl, .rfl⟩

/-- Strong transitions start from one observed layer. -/
inductive Trans_ : Label.{u,v} E → CTreeF E B R (CTree.{u,v} E B R) → CTree.{u,v} E B R → Prop
  | br {c : B.I} (x : B.O c) {k : B.O c → CTree E B R} {l t} :
      Trans_ l (k x).observe t → Trans_ l (.br c k) t
  | guard {t t' : CTree E B R} {l} : Trans_ l t.observe t' → Trans_ l (.guard t) t'
  | step {t : CTree E B R} : Trans_ .tau (.step t) t
  | obs {e : E.I} {k : E.O e → CTree E B R} (x : E.O e) : Trans_ (.obs e x) (.vis e k) (k x)
  | val {r : R} : Trans_ (.val r) (.ret r) .stuck

/-- The transition relation over `CTree`s. -/
def trans (l : Label.{u,v} E) (t u : CTree.{u,v} E B R) : Prop := Trans_ l t.observe u

/-- A tree is stuck if it cannot step. -/
def isStuck (t : CTree E B R) : Prop := ∀ l u, ¬ trans l t u

/-! ## Backward reasoning for `trans` -/

section Backward
variable {l : Label.{u,v} E}

theorem trans_ret (x : X) : trans (.val x) (pure x : CTree E B X) .stuck := .val

theorem trans_vis {e : E.I} (x : E.O e) (k : E.O e → CTree E B X) :
    trans (.obs e x) (.vis e k) (k x) := .obs x

theorem trans_br {c : B.I} {k : B.O c → CTree E B X} {t' : CTree E B X} (x : B.O c)
    (h : trans l (k x) t') : trans l (.br c k) t' := .br x h

theorem trans_step (t : CTree E B X) : trans .tau (.step t) t := .step

theorem trans_guard {t t' : CTree E B X} (h : trans l t t') : trans l (.guard t) t' := .guard h

theorem trans_brS {c : B.I} (k : B.O c → CTree E B X) (x : B.O c) :
    trans .tau (.brS c k) (k x) :=
  trans_br x (trans_step _)

theorem trans_br' {B₁ : Effect.{u}} [B₁ -< B] [LawfulSubeffect B₁ B] {c : B₁.I}
    {k : B₁.O c → CTree E B X} {t' : CTree E B X} (x : B₁.O c) (h : trans l (k x) t') :
    trans l (.br' c k) t' := by
  obtain ⟨y, hy⟩ := LawfulSubeffect.map_surj (E₂ := B) c x
  exact trans_br y (by simpa [hy] using h)

theorem trans_brS' {B₁ : Effect.{u}} [B₁ -< B] [LawfulSubeffect B₁ B] {c : B₁.I}
    (k : B₁.O c → CTree E B X) (x : B₁.O c) : trans .tau (.brS' c k) (k x) :=
  trans_br' x (trans_step _)

theorem trans_vis' {E₁ : Effect.{u}} [E₁ -< E] {e : E₁.I} (k : E₁.O e → CTree E B X)
    (y : E.O (Subeffect.map e).1) :
    trans (.obs (Subeffect.map e).1 y) (.vis' e k) (k ((Subeffect.map e).2 y)) :=
  trans_vis y _

end Backward

/-! ### Bounded branching -/

section BackwardBounded
variable {l : Label.{u,v} E} {t t' u u' : CTree E B X}

section
variable [B2 -< B] [LawfulSubeffect B2 B]
theorem trans_brS2_l : trans .tau (CTree.brS2 t u) t := trans_brS' (B₁ := B2) _ (.up true)
theorem trans_brS2_r : trans .tau (CTree.brS2 t u) u := trans_brS' (B₁ := B2) _ (.up false)
theorem trans_br2_l (h : trans l t t') : trans l (CTree.br2 t u) t' :=
  trans_br' (B₁ := B2) (.up true) h
theorem trans_br2_r (h : trans l u u') : trans l (CTree.br2 t u) u' :=
  trans_br' (B₁ := B2) (.up false) h
end

end BackwardBounded

/-! ## Forward reasoning for `trans` -/

section Forward
variable {l : Label.{u,v} E} {t u : CTree E B X}

theorem trans_ret_inv {x : X} (h : trans l (pure x : CTree E B X) t) : t = .stuck ∧ l = .val x := by
  unfold trans at h; rw [observe_pure] at h
  cases h; exact ⟨rfl, rfl⟩

theorem trans_vis_inv {e : E.I} {k : E.O e → CTree E B X} (h : trans l (.vis e k) u) :
    ∃ x, u = k x ∧ l = .obs e x := by
  unfold trans at h; rw [observe_vis] at h
  cases h with | obs x => exact ⟨x, rfl, rfl⟩

theorem trans_br_inv {c : B.I} {k : B.O c → CTree E B X} (h : trans l (.br c k) u) :
    ∃ n, trans l (k n) u := by
  unfold trans at h; rw [observe_br] at h
  cases h with | br x h => exact ⟨x, h⟩

theorem trans_guard_inv (h : trans l (.guard t) u) : trans l t u := by
  unfold trans at h; rw [observe_guard] at h
  cases h with | guard h => exact h

theorem trans_step_inv (h : trans l (.step t) u) : u = t ∧ l = .tau := by
  unfold trans at h; rw [observe_step] at h
  cases h; exact ⟨rfl, rfl⟩

theorem trans_brS_inv {c : B.I} {k : B.O c → CTree E B X} (h : trans l (.brS c k) u) :
    ∃ n, u = k n ∧ l = .tau :=
  let ⟨n, h⟩ := trans_br_inv h; ⟨n, trans_step_inv h⟩

theorem trans_stuck_inv (h : trans l (.stuck : CTree E B X) u) : False := by
  unfold trans at h; rw [observe_stuck] at h
  cases h

theorem trans_br'_inv {B₁ : Effect.{u}} [B₁ -< B] {c : B₁.I} {k : B₁.O c → CTree E B X}
    (h : trans l (.br' c k) u) : ∃ n, trans l (k n) u :=
  let ⟨_, h⟩ := trans_br_inv h; ⟨_, h⟩

theorem trans_brS'_inv {B₁ : Effect.{u}} [B₁ -< B] {c : B₁.I} {k : B₁.O c → CTree E B X}
    (h : trans l (.brS' c k) u) : ∃ n, u = k n ∧ l = .tau :=
  let ⟨n, h⟩ := trans_br'_inv h; ⟨n, trans_step_inv h⟩

theorem trans_vis'_inv {E₁ : Effect.{u}} [E₁ -< E] {e : E₁.I} {k : E₁.O e → CTree E B X}
    (h : trans l (.vis' e k) u) :
    ∃ y, u = k ((Subeffect.map e).2 y) ∧ l = .obs (Subeffect.map e).1 y :=
  trans_vis_inv h

section Bounded
variable {t t' u : CTree E B X}

theorem trans_br2_inv [B2 -< B] (h : trans l (CTree.br2 t u) t') : trans l t t' ∨ trans l u t' := by
  obtain ⟨⟨_ | _⟩, h⟩ := trans_br'_inv h
  · exact .inr h
  · exact .inl h

theorem trans_brS2_inv [B2 -< B] (h : trans l (CTree.brS2 t u) t') :
    l = .tau ∧ (t' = t ∨ t' = u) := by
  obtain ⟨⟨_ | _⟩, rfl, rfl⟩ := trans_brS'_inv h
  · exact ⟨rfl, .inr rfl⟩
  · exact ⟨rfl, .inl rfl⟩

end Bounded

/-! Inversion rules based on the label -/

theorem Trans_.val_inv {x : Y} {T : CTreeF E B X (CTree E B X)} {U : CTree E B X}
    (h : Trans_ (.val x) T U) : U = .stuck := by
  generalize hl : (Label.val x : Label.{u,v} E) = l at h
  induction h with
  | br _ _ ih => exact ih hl
  | guard _ ih => exact ih hl
  | step => cases hl
  | obs => cases hl
  | val => rfl

theorem trans_val_inv {x : Y} (h : trans (.val x) t u) : u = .stuck := Trans_.val_inv h

theorem trans_val_invT {x : Y} (h : trans (.val x) t u) : X = Y := by
  unfold trans at h
  generalize t.observe = T at h
  generalize hl : (Label.val x : Label.{u,v} E) = l at h
  induction h with
  | br _ _ ih => exact ih hl
  | guard _ ih => exact ih hl
  | step => cases hl
  | obs => cases hl
  | val => exact (val_eq_invT hl).symm

end Forward

/-! ## Stuck processes -/

section Stuck
variable {l : Label.{u,v} E} {t u : CTree E B X}

theorem stuck_isStuck : isStuck (.stuck : CTree E B X) := fun _ _ h => trans_stuck_inv h

theorem br_empty_isStuck {c : B.I} (k : B.O c → CTree E B X) (hc : B.O c → False) :
    isStuck (.br c k) :=
  fun _ _ h => let ⟨n, _⟩ := trans_br_inv h; hc n

theorem spin_gen_isStuck (c : B.I) : isStuck (CTree.spin_gen c : CTree E B X) := by
  intro l u h
  let t : CTree E B X := .spin_gen c
  have no {l o u} (d : Trans_ l o u) : o = t.observe ∨ o = .guard t → False := by
    induction d with
    | br _ _ ih => rintro (e | e) <;> cases e; exact ih (.inr rfl)
    | guard _ ih => rintro (e | e) <;> cases e; exact ih (.inl rfl)
    | _ => rintro (e | e) <;> cases e
  exact no h (.inl rfl)

theorem spin_isStuck : isStuck (CTree.spin : CTree E B X) := by
  intro l u h
  unfold trans at h
  generalize he : (CTree.spin : CTree E B X).observe = o at h
  induction h with
  | guard _ ih => cases he; exact ih rfl
  | _ => cases he

theorem spinS_not_isStuck : ¬ isStuck (CTree.spinS : CTree E B X) :=
  fun h => h .tau (.guard .spinS) Trans_.step

end Stuck

theorem trans_iter {I : Type (max u v)} {i : I} {s : I → CTree E B (I ⊕ X)}
    {l : Label.{u,v} E} {u} :
    trans l (.iter i s) u ↔ trans l (s i >>= CTree.iterK s) u := by rw [trans, observe_iter]; rfl

theorem trans_lift {t : CTree.{u,v} E B X} {l : Label.{u,max v w} E}
    {u' : CTree.{u,max v w} E B (ULift.{w} X)} :
    trans l (CTree.lift.{u,v,w} t) u' ↔
      ∃ (l₀ : Label.{u,v} E) (u : CTree.{u,v} E B X),
        l = Label.lift.{u,v,w} l₀ ∧ u' = CTree.lift.{u,v,w} u ∧ trans l₀ t u := by
  unfold trans
  rw [observe_lift]
  generalize t.observe = p
  constructor
  · intro h
    generalize he : CTreeF.map.{u,v,_,_,max v w} ULift.up CTree.lift p = o at h
    induction h generalizing p with
    | br x _ ih =>
      cases p <;> cases he
      obtain ⟨l₀, u, hl, hu, ht⟩ := ih (p := _) (observe_lift.{u,v,w} _).symm
      exact ⟨l₀, u, hl, hu, .br x ht⟩
    | guard _ ih =>
      cases p <;> cases he
      obtain ⟨l₀, u, hl, hu, ht⟩ := ih (p := _) (observe_lift.{u,v,w} _).symm
      exact ⟨l₀, u, hl, hu, .guard ht⟩
    | step => cases p <;> cases he; exact ⟨.tau, _, rfl, rfl, .step⟩
    | obs x => cases p <;> cases he; exact ⟨.obs _ x, _, rfl, rfl, .obs x⟩
    | val => cases p <;> cases he; exact ⟨.val _, .stuck, rfl, rfl, .val⟩
  · rintro ⟨l₀, u, rfl, rfl, h⟩
    induction h with
    | br x _ ih => exact .br x (by rw [observe_lift]; exact ih)
    | guard _ ih => exact .guard (by rw [observe_lift]; exact ih)
    | step => exact .step
    | obs x => exact .obs x
    | val => exact .val

theorem isStuck_lift {t : CTree.{u,v} E B X} :
    isStuck (CTree.lift.{u,v,w} t) ↔ isStuck t := by
  constructor
  · intro hs l u h
    exact hs _ _ (trans_lift.2 ⟨l, u, rfl, rfl, h⟩)
  · intro hs l u h
    obtain ⟨l₀, u₀, _, _, h₀⟩ := trans_lift.1 h
    exact hs l₀ u₀ h₀

section EquTransport
variable {t t' u u' : CTree E B X} {l : Label.{u,v} E}

theorem trans_equ_l (h : t ≅ t') (ht : trans l t u) : ∃ u', trans l t' u' ∧ u ≅ u' :=
  matchLayer ht (equ_unfold.1 h)
where
  matchLayer {l : Label.{u,v} E} {o p : CTreeF E B X (CTree E B X)} {v : CTree E B X}
      (ht : Trans_ l o v) (he : EqF equ o p) : ∃ v', Trans_ l p v' ∧ v ≅ v' := by
    induction ht generalizing p with
    | br x _ ih =>
      cases he with
      | br _ hk =>
        obtain ⟨v', ht', hv⟩ := ih (equ_unfold.1 (hk x))
        exact ⟨v', .br x ht', hv⟩
    | guard _ ih =>
      cases he with
      | guard h =>
        obtain ⟨v', ht', hv⟩ := ih (equ_unfold.1 h)
        exact ⟨v', .guard ht', hv⟩
    | step => cases he with | step h => exact ⟨_, .step, h⟩
    | obs x => cases he with | vis _ hk => exact ⟨_, .obs x, hk x⟩
    | val => cases he; exact ⟨_, .val, equ_refl _⟩

theorem trans_equ_r (h : t ≅ t') (ht : trans l t' u') : ∃ u, trans l t u ∧ u ≅ u' := by
  obtain ⟨u, hu, he⟩ := trans_equ_l (equ_symm h) ht
  exact ⟨u, hu, equ_symm he⟩

theorem isStuck_equ (h : t ≅ u) : isStuck t ↔ isStuck u := by
  constructor
  · intro hs l v hv
    obtain ⟨w, hw, _⟩ := trans_equ_r h hv
    exact hs l w hw
  · intro hs l v hv
    obtain ⟨w, hw, _⟩ := trans_equ_l h hv
    exact hs l w hw

end EquTransport

section Bind
variable {l : Label.{u,v} E} {t : CTree E B X} {k : X → CTree E B Y} {u : CTree E B Y}

theorem trans_bind_inv (h : trans l (t >>= k) u) :
    (¬ IsVal l ∧ ∃ t', trans l t t' ∧ u = t' >>= k) ∨
      (∃ x, trans (.val x) t .stuck ∧ trans l (k x) u) := by
  unfold trans at *
  generalize ht : (t >>= k).observe = o at h
  induction h generalizing t with
  | @br c x g l u h ih =>
    rcases observe_bind_br_inv ht with ⟨r, hr, hk⟩ | ⟨g₀, hg, he⟩
    · rw [hr]; exact .inr ⟨r, .val, hk ▸ Trans_.br x h⟩
    · rw [hg]
      rcases ih (t := g₀ x) (by rw [he x]) with ⟨hl, t', h₁, h₂⟩ | ⟨y, h₁, h₂⟩
      · exact .inl ⟨hl, t', .br x h₁, h₂⟩
      · exact .inr ⟨y, .br x h₁, h₂⟩
  | @guard t₁ t' l h ih =>
    rcases observe_bind_guard_inv ht with ⟨r, hr, hk⟩ | ⟨t₀, hg, rfl⟩
    · rw [hr]; exact .inr ⟨r, .val, hk ▸ Trans_.guard h⟩
    · rw [hg]
      rcases ih (t := t₀) rfl with ⟨hl, t', h₁, h₂⟩ | ⟨y, h₁, h₂⟩
      · exact .inl ⟨hl, t', .guard h₁, h₂⟩
      · exact .inr ⟨y, .guard h₁, h₂⟩
  | step =>
    rcases observe_bind_step_inv ht with ⟨r, hr, hk⟩ | ⟨t₀, hs, rfl⟩
    · rw [hr]; exact .inr ⟨r, .val, hk ▸ Trans_.step⟩
    · rw [hs]; exact .inl ⟨isVal_tau, t₀, .step, rfl⟩
  | obs x =>
    rcases observe_bind_vis_inv ht with ⟨r, hr, hk⟩ | ⟨g₀, hv, he⟩
    · rw [hr]; exact .inr ⟨r, .val, hk ▸ Trans_.obs x⟩
    · rw [hv]; exact .inl ⟨isVal_obs, g₀ x, .obs x, he x⟩
  | val =>
    obtain ⟨r, hr, hk⟩ := observe_bind_ret_inv ht
    rw [hr]; exact .inr ⟨r, .val, hk ▸ Trans_.val⟩

theorem trans_bind_inv_l (h : trans l (t >>= k) u) : ∃ l' t', trans l' t t' := by
  rcases trans_bind_inv h with ⟨_, t', h, _⟩ | ⟨x, h, _⟩
  · exact ⟨_, _, h⟩
  · exact ⟨_, _, h⟩

theorem trans_bind_l {u : CTree E B X} (hl : ¬ IsVal l) (h : trans l t u) :
    trans l (t >>= k) (u >>= k) := by
  unfold trans at *
  rw [observe_bind]
  generalize t.observe = o at *
  induction h with
  | br x _ ih => exact .br x (by rw [observe_bind]; exact ih hl)
  | guard _ ih => exact .guard (by rw [observe_bind]; exact ih hl)
  | step => exact .step
  | obs x => exact .obs x
  | val => exact absurd (IsVal.val _) hl

theorem trans_bind_r {x : X} (h₁ : trans (.val x) t .stuck) (h₂ : trans l (k x) u) :
    trans l (t >>= k) u := by
  unfold trans at *
  rw [observe_bind]
  generalize t.observe = o at *
  generalize hl : (Label.val x : Label.{u,v} E) = lv at h₁
  generalize (CTree.stuck : CTree E B X) = s at h₁
  induction h₁ with
  | br x _ ih => exact .br x (by rw [observe_bind]; exact ih hl)
  | guard _ ih => exact .guard (by rw [observe_bind]; exact ih hl)
  | step => cases hl
  | obs => cases hl
  | val => cases val_eq_inv hl; exact h₂

theorem isStuck_bind (h : isStuck t) : isStuck (t >>= k) := by
  intro l u hu
  rcases trans_bind_inv_l hu with ⟨l', t', ht'⟩
  exact h l' t' ht'

end Bind

/-! ## Triggers -/

section Trigger
variable {Y : Type u} {e : E.I} {k : E.O e → CTree.{u,0} E B Y}

theorem trans_trigger (x : E.O e) : trans (.obs e x) (CTree.trigger e >>= k) (k x) := by
  rw [bind_trigger]; exact trans_vis x k

theorem trans_trigger' (x : E.O e) (t : CTree.{u,0} E B Y) :
    trans (.obs e x) (CTree.trigger e >>= fun _ => t) t :=
  trans_trigger (k := fun _ => t) x

theorem trans_trigger_inv {l : Label.{u,0} E} {u : CTree.{u,0} E B Y}
    (h : trans l (CTree.trigger e >>= k) u) : ∃ x, u = k x ∧ l = .obs e x := by
  rw [bind_trigger] at h; exact trans_vis_inv h

end Trigger

end CTree
