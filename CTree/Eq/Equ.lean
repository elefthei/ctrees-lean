/- SPDX-License-Identifier: MIT -/
module

public import CTree.Core.Definitions
public import CTree.Eq.FixedPoint

/-!
# Structural equality

Rocq's `equ eq` (`≅`) relates trees with matching observations at every depth.
Lean equality distinguishes different loop presentations.
-/

@[expose] public section
universe u v w

namespace CTree
open CTree.FixedPoint CTree
open Event (Effect)

variable {E B : Effect.{u}} {R X Y : Type (max u v)}

/-- One layer of structural equality, relating the children by `R`. -/
inductive EqF (R : CTree E B X → CTree E B X → Prop) :
    CTreeF E B X (CTree E B X) → CTreeF E B X (CTree E B X) → Prop
  | ret (r : X) : EqF R (.ret r) (.ret r)
  | stuck : EqF R .stuck .stuck
  | step {t u} : R t u → EqF R (.step t) (.step u)
  | guard {t u} : R t u → EqF R (.guard t) (.guard u)
  | vis (e : E.I) {k₁ k₂ : E.O e → CTree E B X} :
      (∀ x, R (k₁ x) (k₂ x)) → EqF R (.vis e k₁) (.vis e k₂)
  | br (c : B.I) {k₁ k₂ : B.O c → CTree E B X} :
      (∀ x, R (k₁ x) (k₂ x)) → EqF R (.br c k₁) (.br c k₂)

theorem EqF.mono {R S : CTree E B X → CTree E B X → Prop} (hRS : ∀ t u, R t u → S t u)
    {ot ou : CTreeF E B X (CTree E B X)} (h : EqF R ot ou) : EqF S ot ou := by
  cases h with
  | ret => exact .ret _
  | stuck => exact .stuck
  | step h => exact .step (hRS _ _ h)
  | guard h => exact .guard (hRS _ _ h)
  | vis e h => exact .vis e fun x => hRS _ _ (h x)
  | br c h => exact .br c fun x => hRS _ _ (h x)

theorem EqF.refl {R : CTree E B X → CTree E B X → Prop} (hR : ∀ t, R t t) :
    ∀ ot : CTreeF E B X (CTree E B X), EqF R ot ot
  | .ret r => .ret r
  | .stuck => .stuck
  | .step _ => .step (hR _)
  | .guard _ => .guard (hR _)
  | .vis e _ => .vis e fun _ => hR _
  | .br c _ => .br c fun _ => hR _

theorem EqF.symm {R S : Rel (CTree E B X) (CTree E B X)} {o p}
    (hr : ∀ a b, R a b → S b a) (h : EqF R o p) : EqF S p o := by
  cases h <;> constructor <;> solve_by_elim

theorem EqF.trans {R S : Rel (CTree E B X) (CTree E B X)} {o p q}
    (h : EqF R o p) (h' : EqF S p q) : EqF (fun a c => ∃ b, R a b ∧ S b c) o q := by
  cases h <;> cases h' <;> constructor
  all_goals first | exact ⟨_, ‹_›, ‹_›⟩ | exact fun _ => ⟨_, by solve_by_elim, by solve_by_elim⟩

def equF : Rel (CTree E B X) (CTree E B X) →o Rel (CTree E B X) (CTree E B X) where
  toFun R t u := EqF R t.observe u.observe
  monotone' _ _ h _ _ := EqF.mono h

def equ : Rel (CTree E B X) (CTree E B X) := OrderHom.gfp equF
scoped infix:50 " ≅ " => equ

section Equality
variable {t u v : CTree E B X}

theorem equ_unfold : t ≅ u ↔ EqF equ t.observe u.observe :=
  ⟨gfp_pfp (b := equF) t u, b_chain (gfp_chain equF) t u⟩

theorem equ_coind (R : Rel (CTree E B X) (CTree E B X))
    (h : ∀ t u, R t u → EqF R t.observe u.observe) : ∀ t u, R t u → t ≅ u := equF.le_gfp h

theorem equ_coind_upto (R : Rel (CTree E B X) (CTree E B X))
    (h : ∀ t u, R t u → EqF (fun a b => R a b ∨ a ≅ b) t.observe u.observe) :
    ∀ t u, R t u → t ≅ u := by
  intro t u hR
  refine equ_coind (fun a b => R a b ∨ a ≅ b) ?_ t u (.inl hR)
  rintro a b (hab | hab)
  · exact h a b hab
  · exact EqF.mono (fun _ _ => Or.inr) (equ_unfold.1 hab)

theorem eq_equ : t = u → t ≅ u := equ_coind Eq (by rintro t _ rfl; exact EqF.refl (fun _ => rfl) _) t u

@[refl] theorem equ_refl (t : CTree E B X) : t ≅ t := eq_equ rfl

theorem equ_of_observe_eq (h : t.observe = u.observe) : t ≅ u :=
  equ_unfold.2 (h ▸ EqF.refl equ_refl _)

/-- Reconstructing the observed layer preserves structural equality. -/
theorem equ_toTree (t : CTree E B X) : t ≅ t.observe.toTree :=
  equ_of_observe_eq (observe_toTree _).symm

@[symm] theorem equ_symm (h : t ≅ u) : u ≅ t :=
  equ_coind (flip equ) (fun _ _ hab => EqF.symm (fun _ _ => id) (equ_unfold.1 hab)) u t h

@[trans] theorem equ_trans (h : t ≅ u) (h' : u ≅ v) : t ≅ v := by
  apply equ_coind (fun a c => ∃ b, a ≅ b ∧ b ≅ c) _ t v ⟨u, h, h'⟩
  rintro a c ⟨b, hab, hbc⟩
  exact (equ_unfold.1 hab).trans (equ_unfold.1 hbc)

theorem equ_equivalence : Equivalence (@equ E B X) := ⟨equ_refl, equ_symm, equ_trans⟩

theorem step_equ (h : t ≅ u) : t.step ≅ u.step := equ_unfold.2 (.step h)
theorem guard_equ (h : t ≅ u) : t.guard ≅ u.guard := equ_unfold.2 (.guard h)
theorem vis_equ {e : E.I} {k k' : E.O e → CTree E B X} (h : ∀ x, k x ≅ k' x) :
    vis e k ≅ vis e k' := equ_unfold.2 (.vis e h)
theorem br_equ {c : B.I} {k k' : B.O c → CTree E B X} (h : ∀ x, k x ≅ k' x) :
    br c k ≅ br c k' := equ_unfold.2 (.br c h)
theorem brS_equ {c : B.I} {k k' : B.O c → CTree E B X} (h : ∀ x, k x ≅ k' x) :
    brS c k ≅ brS c k' := br_equ fun x => step_equ (h x)

theorem lift_equ (h : t ≅ u) : CTree.lift.{u,v,w} t ≅ CTree.lift u := by
  let R (a b : CTree.{u,max v w} E B (ULift.{w} X)) :=
    ∃ t u : CTree E B X, t ≅ u ∧ a = lift t ∧ b = lift u
  have next {t u : CTree E B X} (h : t ≅ u) : R (lift t) (lift u) := ⟨_, _, h, rfl, rfl⟩
  refine equ_coind R ?_ _ _ (next h)
  rintro _ _ ⟨t, u, h, rfl, rfl⟩
  rw [observe_lift, observe_lift]
  have ho := equ_unfold.1 h
  generalize t.observe = o, u.observe = p at ho ⊢
  cases ho with
  | ret => exact .ret _
  | stuck => exact .stuck
  | step h => exact .step (next h)
  | guard h => exact .guard (next h)
  | vis e h => exact .vis e fun x => next (h x)
  | br c h => exact .br c fun x => next (h x)

end Equality

section BindEqu
variable {t t' : CTree E B X} {k k' : X → CTree E B Y}

theorem bind_equ (ht : t ≅ t') (hk : ∀ x, k x ≅ k' x) : (t >>= k) ≅ (t' >>= k') := by
  let R (a b : CTree E B Y) := ∃ v w : CTree E B X, v ≅ w ∧ a = (v >>= k) ∧ b = (w >>= k')
  have next {v w : CTree E B X} (h : v ≅ w) : R (v >>= k) (w >>= k') := ⟨v, w, h, rfl, rfl⟩
  refine equ_coind_upto R ?_ _ _ (next ht)
  rintro _ _ ⟨v, w, hvw, rfl, rfl⟩
  rw [observe_bind, observe_bind]
  have h := equ_unfold.1 hvw
  generalize v.observe = o, w.observe = p at h ⊢
  cases h with
  | ret x => exact EqF.mono (fun _ _ => Or.inr) (equ_unfold.1 (hk x))
  | stuck => exact .stuck
  | step h => exact .step (.inl (next h))
  | guard h => exact .guard (.inl (next h))
  | vis e h => exact .vis e fun x => .inl (next (h x))
  | br c h => exact .br c fun x => .inl (next (h x))

/-- A common prefix with continuations related by `R` or structural equality. -/
def BindClos (R : Rel (CTree E B X) (CTree E B X)) (a b : CTree E B X) : Prop :=
  ∃ (Z : Type (max u v)) (t : CTree E B Z) (k k' : Z → CTree E B X),
    (∀ z, R (k z) (k' z) ∨ k z ≅ k' z) ∧ a = t >>= k ∧ b = t >>= k'

theorem BindClos.of_rel {R : Rel (CTree E B X) (CTree E B X)} {a b} (h : R a b) :
    BindClos R a b :=
  ⟨PUnit.{max u v + 1}, .ret ⟨⟩, fun _ => a, fun _ => b, fun _ => .inl h, rfl, rfl⟩

/-- A guard after an arbitrary handler puts the related continuations below one observation. -/
theorem EqF.bind_guard {R : Rel (CTree E B X) (CTree E B X)}
    (t : CTree E B Y) (k k' : Y → CTree E B X) (hk : ∀ z, R (k z) (k' z)) :
    EqF (BindClos R) (t >>= fun z => .guard (k z)).observe (t >>= fun z => .guard (k' z)).observe := by
  have child (q : CTree E B Y) :
      BindClos R (q >>= fun z => .guard (k z)) (q >>= fun z => .guard (k' z)) :=
    ⟨Y, q >>= fun z => .guard (pure z), k, k', fun z => .inl (hk z),
      by rw [bind_assoc]; rfl, by rw [bind_assoc]; rfl⟩
  rw [observe_bind, observe_bind]
  cases t.observe with
  | ret z => exact .guard (.of_rel (hk z))
  | stuck => exact .stuck
  | step q => exact .step (child q)
  | guard q => exact .guard (child q)
  | vis e g => exact .vis e fun x => child (g x)
  | br c g => exact .br c fun x => child (g x)

/-- Coinduction may leave a common monadic prefix on each pair of children. -/
theorem equ_coind_upto_bind (R : Rel (CTree E B X) (CTree E B X))
    (h : ∀ t u, R t u → EqF (BindClos R) t.observe u.observe) : ∀ t u, R t u → t ≅ u := by
  have base (a b : CTree E B X) (hab : R a b ∨ a ≅ b) : BindClos R a b :=
    ⟨PUnit.{max u v + 1}, .ret ⟨⟩, fun _ => a, fun _ => b, fun _ => hab, rfl, rfl⟩
  intro a b hab
  refine equ_coind (BindClos R) ?_ a b (base a b (.inl hab))
  rintro _ _ ⟨Z, t, k, k', hk, rfl, rfl⟩
  have next (q : CTree E B Z) : BindClos R (q >>= k) (q >>= k') := ⟨Z, q, k, k', hk, rfl, rfl⟩
  rw [observe_bind, observe_bind]
  cases t.observe with
  | ret z =>
    rcases hk z with hz | hz
    · exact h _ _ hz
    · exact EqF.mono (fun a b he => base a b (.inr he)) (equ_unfold.1 hz)
  | stuck => exact .stuck
  | step q => exact .step (next q)
  | guard q => exact .guard (next q)
  | vis e k₀ => exact .vis e fun x => next (k₀ x)
  | br c k₀ => exact .br c fun x => next (k₀ x)

theorem bind_equ_l (ht : t ≅ t') : (t >>= k) ≅ (t' >>= k) :=
  bind_equ ht fun x => equ_refl (k x)

theorem bind_equ_r (hk : ∀ x, k x ≅ k' x) : (t >>= k) ≅ (t >>= k') :=
  bind_equ (equ_refl t) hk

theorem map_equ (f : X → Y) (ht : t ≅ t') : (f <$> t) ≅ (f <$> t') := by
  rw [map_eq_bind_pure, map_eq_bind_pure]
  exact bind_equ_l ht

end BindEqu

variable {I : Type (max u v)} in
/-- Pointwise equivalent loop bodies have equivalent iterations at the same state. -/
theorem iter_equ {s s' : I → CTree E B (I ⊕ X)} (h : ∀ j, s j ≅ s' j) (i : I) :
    iter i s ≅ iter i s' := by
  let R (a b : CTree E B X) :=
    (∃ j, a = iter j s ∧ b = iter j s') ∨
    ∃ v w, v ≅ w ∧ a = (v >>= iterK s) ∧ b = (w >>= iterK s')
  have next {v w : CTree E B (I ⊕ X)} (hw : v ≅ w) : R (v >>= iterK s) (w >>= iterK s') :=
    .inr ⟨v, w, hw, rfl, rfl⟩
  have turn {o p : CTreeF E B (I ⊕ X) (CTree E B (I ⊕ X))} (hw : EqF equ o p) :
      EqF (fun a b => R a b ∨ a ≅ b) (o.bind (iterK s)) (p.bind (iterK s')) := by
    cases hw with
    | ret z => cases z with
      | inl j => exact .guard (.inl (.inl ⟨j, rfl, rfl⟩))
      | inr x => exact .ret x
    | stuck => exact .stuck
    | step hv => exact .step (.inl (next hv))
    | guard hv => exact .guard (.inl (next hv))
    | vis e hv => exact .vis e fun x => .inl (next (hv x))
    | br c hv => exact .br c fun x => .inl (next (hv x))
  refine equ_coind_upto R ?_ _ _ (.inl ⟨i, rfl, rfl⟩)
  rintro _ _ (⟨j, rfl, rfl⟩ | ⟨v, w, hw, rfl, rfl⟩)
  · simp only [observe_iter, observe_bind]
    exact turn (equ_unfold.1 (h j))
  · simp only [observe_bind]
    exact turn (equ_unfold.1 hw)

section Loops
variable {I : Type (max u v)} {i : I} {s : I → CTree.{u,v} E B (I ⊕ X)}

/-- Codiagonal law: both ways of continuing a nested iteration become one guarded back edge. -/
theorem iter_codiagonal (k : I → CTree E B (I ⊕ (I ⊕ X))) (i : I) :
    (iter i fun j => iter j k) ≅ (iter i fun j => Sum.elim Sum.inl id <$> k j) := by
  let inner := fun j => iter j k
  let merge : I ⊕ (I ⊕ X) → I ⊕ X := Sum.elim Sum.inl id
  let flat := fun j => merge <$> k j
  let nestedK := fun z => iterK k z >>= iterK inner
  let flatK := iterK flat ∘ merge
  have resume (j : I) : (inner j >>= iterK inner).observe = (k j >>= nestedK).observe := calc
    _ = ((k j >>= iterK k) >>= iterK inner).observe := by
      simp only [observe_bind, inner, observe_iter]
    _ = _ := by rw [bind_assoc]
  have enter (j : I) := (observe_iter j inner).trans (resume j)
  have single (j : I) : (iter j flat).observe = (k j >>= flatK).observe :=
    (observe_iter j flat).trans (congrArg observe (bind_map merge (k j) (iterK flat)))
  -- The residual body is shared; only the two continuations differ.
  let S (a b : CTree E B X) := ∃ v : CTree E B (I ⊕ (I ⊕ X)),
    a.observe = (v >>= nestedK).observe ∧ b.observe = (v >>= flatK).observe
  refine equ_coind S ?_ _ _ ⟨k i, enter i, single i⟩
  rintro a b ⟨v, ha, hb⟩
  rw [ha, hb, observe_bind, observe_bind]
  cases v.observe with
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

theorem iter_unfold : iter i s ≅ s i >>= iterK s := equ_of_observe_eq (observe_iter i s)
theorem spin_unfold : (spin : CTree E B X) ≅ .guard .spin := equ_of_observe_eq rfl
theorem spinS_unfold : (spinS : CTree E B X) ≅ .step (.guard .spinS) := equ_of_observe_eq rfl
theorem spin_gen_unfold (c : B.I) : (spin_gen c : CTree E B X) ≅ .br c (fun _ => .guard (.spin_gen c)) :=
  equ_of_observe_eq rfl
theorem spinS_gen_unfold (c : B.I) : (spinS_gen c : CTree E B X) ≅ .brS c (fun _ => .guard (.spinS_gen c)) :=
  equ_of_observe_eq rfl
theorem forever_unfold (k : X → CTree E B X) (i : X) :
    forever k i ≅ k i >>= fun j => .guard (forever k j) := equ_of_observe_eq (observe_forever k i)
theorem iterS_unfold : iterS s i ≅ s i >>= fun
    | .inl j => .step (.guard (iterS s j)) | .inr r => .ret r := equ_of_observe_eq (observe_iterS s i)

end Loops

/-! ## Constructor mismatches -/

section Mismatch
variable {r r' : R} {t t' : CTree E B R} {e e' : E.I} {c c' : B.I}
  {ke : E.O e → CTree E B R} {ke' : E.O e' → CTree E B R}
  {kc : B.O c → CTree E B R} {kc' : B.O c' → CTree E B R}

@[simp] theorem pure_ne_stuck : (pure r : CTree E B R) ≠ .stuck := nofun
@[simp] theorem pure_ne_step : (pure r : CTree E B R) ≠ .step t' := nofun
@[simp] theorem pure_ne_guard : (pure r : CTree E B R) ≠ .guard t' := nofun
@[simp] theorem pure_ne_vis : (pure r : CTree E B R) ≠ .vis e' ke' := nofun
@[simp] theorem pure_ne_br : (pure r : CTree E B R) ≠ .br c' kc' := nofun
@[simp] theorem stuck_ne_pure : (.stuck : CTree E B R) ≠ pure r' := nofun
@[simp] theorem stuck_ne_step : (.stuck : CTree E B R) ≠ .step t' := nofun
@[simp] theorem stuck_ne_guard : (.stuck : CTree E B R) ≠ .guard t' := nofun
@[simp] theorem stuck_ne_vis : (.stuck : CTree E B R) ≠ .vis e' ke' := nofun
@[simp] theorem stuck_ne_br : (.stuck : CTree E B R) ≠ .br c' kc' := nofun
@[simp] theorem step_ne_pure : (.step t : CTree E B R) ≠ pure r' := nofun
@[simp] theorem step_ne_stuck : (.step t : CTree E B R) ≠ .stuck := nofun
@[simp] theorem step_ne_guard : (.step t : CTree E B R) ≠ .guard t' := nofun
@[simp] theorem step_ne_vis : (.step t : CTree E B R) ≠ .vis e' ke' := nofun
@[simp] theorem step_ne_br : (.step t : CTree E B R) ≠ .br c' kc' := nofun
@[simp] theorem guard_ne_pure : (.guard t : CTree E B R) ≠ pure r' := nofun
@[simp] theorem guard_ne_stuck : (.guard t : CTree E B R) ≠ .stuck := nofun
@[simp] theorem guard_ne_step : (.guard t : CTree E B R) ≠ .step t' := nofun
@[simp] theorem guard_ne_vis : (.guard t : CTree E B R) ≠ .vis e' ke' := nofun
@[simp] theorem guard_ne_br : (.guard t : CTree E B R) ≠ .br c' kc' := nofun
@[simp] theorem vis_ne_pure : (.vis e ke : CTree E B R) ≠ pure r' := nofun
@[simp] theorem vis_ne_stuck : (.vis e ke : CTree E B R) ≠ .stuck := nofun
@[simp] theorem vis_ne_step : (.vis e ke : CTree E B R) ≠ .step t' := nofun
@[simp] theorem vis_ne_guard : (.vis e ke : CTree E B R) ≠ .guard t' := nofun
@[simp] theorem vis_ne_br : (.vis e ke : CTree E B R) ≠ .br c' kc' := nofun
@[simp] theorem br_ne_pure : (.br c kc : CTree E B R) ≠ pure r' := nofun
@[simp] theorem br_ne_stuck : (.br c kc : CTree E B R) ≠ .stuck := nofun
@[simp] theorem br_ne_step : (.br c kc : CTree E B R) ≠ .step t' := nofun
@[simp] theorem br_ne_guard : (.br c kc : CTree E B R) ≠ .guard t' := nofun
@[simp] theorem br_ne_vis : (.br c kc : CTree E B R) ≠ .vis e' ke' := nofun

@[simp] theorem pure_eq_pure_iff : (pure r : CTree E B R) = pure r' ↔ r = r' := by
  simp [← ret_eq_pure]

theorem vis_eq_vis_iff' : (.vis e ke : CTree E B R) = .vis e' ke' ↔ e = e' ∧ HEq ke ke' := by
  simp only [CTree.vis.injEq]

theorem br_eq_br_iff' : (.br c kc : CTree E B R) = .br c' kc' ↔ c = c' ∧ HEq kc kc' := by
  simp only [CTree.br.injEq]

theorem spin_ne_pure : (CTree.spin : CTree E B R) ≠ pure r := nofun
theorem spin_ne_stuck : (CTree.spin : CTree E B R) ≠ .stuck := nofun
theorem spinS_ne_pure : (CTree.spinS : CTree E B R) ≠ pure r := nofun
theorem spinS_ne_stuck : (CTree.spinS : CTree E B R) ≠ .stuck := nofun

theorem not_equ_of_observe {t u : CTree E B R}
    (h : ¬ EqF (fun _ _ => True) t.observe u.observe) : ¬ t ≅ u :=
  fun H => h (EqF.mono (fun _ _ _ => trivial) (equ_unfold.1 H))
@[simp] theorem spin_not_equ_pure : ¬ (spin : CTree E B R) ≅ pure r :=
  not_equ_of_observe (by simp only [observe_spin, observe_pure]; intro h; cases h)
@[simp] theorem spin_not_equ_stuck : ¬ (spin : CTree E B R) ≅ .stuck :=
  not_equ_of_observe (by simp only [observe_spin, observe_stuck]; intro h; cases h)
@[simp] theorem spinS_not_equ_pure : ¬ (spinS : CTree E B R) ≅ pure r :=
  not_equ_of_observe (by simp only [observe_spinS, observe_pure]; intro h; cases h)
@[simp] theorem spinS_not_equ_stuck : ¬ (spinS : CTree E B R) ≅ .stuck :=
  not_equ_of_observe (by simp only [observe_spinS, observe_stuck]; intro h; cases h)
@[simp] theorem spin_not_equ_spinS : ¬ (spin : CTree E B R) ≅ spinS :=
  not_equ_of_observe (by simp only [observe_spin, observe_spinS]; intro h; cases h)

end Mismatch

/-! ## Equations of atomic trees -/

section Atomic
variable {Y : Type u}

@[simp] theorem bind_trigger (e : E.I) (k : E.O e → CTree E B Y) :
    CTree.trigger e >>= k = .vis e k := by
  simp [CTree.trigger]

@[simp] theorem bind_branch (c : B.I) (k : B.O c → CTree E B Y) :
    CTree.branch c >>= k = .br c k := by
  simp [CTree.branch]

@[simp] theorem bind_trigger' {E₁ : Effect.{u}} [E₁ -< E] (e : E₁.I) (k : E₁.O e → CTree E B Y) :
    CTree.trigger' E₁ e >>= k = .vis' e k := by
  simp [CTree.trigger']

@[simp] theorem bind_branch' {B₁ : Effect.{u}} [B₁ -< B] (c : B₁.I) (k : B₁.O c → CTree E B Y) :
    CTree.branch' B₁ c >>= k = .br' c k := by
  simp [CTree.branch']

end Atomic

section BindInv
variable {t : CTree E B X} {k : X → CTree E B Y}

theorem observe_bind_ret_inv {r : Y} (h : (t >>= k).observe = .ret r) :
    ∃ x, t.observe = .ret x ∧ (k x).observe = .ret r := by
  rw [observe_bind] at h
  generalize t.observe = o at *
  cases o with
  | ret x => exact ⟨x, rfl, h⟩
  | _ => cases h

theorem observe_bind_stuck_inv  (h : (t >>= k).observe = .stuck) :
    (∃ x, t.observe = .ret x ∧ (k x).observe = .stuck) ∨
      t.observe = .stuck := by
  rw [observe_bind] at h
  generalize t.observe = o at *
  cases o with
  | ret x => exact .inl ⟨x, rfl, h⟩
  | stuck => exact .inr rfl
  | _ => cases h

theorem observe_bind_guard_inv {u : CTree E B Y} (h : (t >>= k).observe = .guard u) :
    (∃ x, t.observe = .ret x ∧ (k x).observe = .guard u) ∨
      ∃ t', t.observe = .guard t' ∧ u = t' >>= k := by
  rw [observe_bind] at h
  generalize t.observe = o at *
  cases o with
  | ret x => exact .inl ⟨x, rfl, h⟩
  | guard t' => cases h; exact .inr ⟨_, rfl, rfl⟩
  | _ => cases h

theorem observe_bind_step_inv {u : CTree E B Y} (h : (t >>= k).observe = .step u) :
    (∃ x, t.observe = .ret x ∧ (k x).observe = .step u) ∨
      ∃ t', t.observe = .step t' ∧ u = t' >>= k := by
  rw [observe_bind] at h
  generalize t.observe = o at *
  cases o with
  | ret x => exact .inl ⟨x, rfl, h⟩
  | step t' => cases h; exact .inr ⟨_, rfl, rfl⟩
  | _ => cases h

theorem observe_bind_vis_inv {e : E.I} {g : E.O e → CTree E B Y} (h : (t >>= k).observe = .vis e g) :
    (∃ x, t.observe = .ret x ∧ (k x).observe = .vis e g) ∨
      ∃ k₀, t.observe = .vis e k₀ ∧ ∀ x, g x = k₀ x >>= k := by
  rw [observe_bind] at h
  generalize t.observe = o at *
  cases o with
  | ret x => exact .inl ⟨x, rfl, h⟩
  | vis _ k₀ => cases h; exact .inr ⟨_, rfl, fun _ => rfl⟩
  | _ => cases h

theorem observe_bind_br_inv {c : B.I} {g : B.O c → CTree E B Y} (h : (t >>= k).observe = .br c g) :
    (∃ x, t.observe = .ret x ∧ (k x).observe = .br c g) ∨
      ∃ k₀, t.observe = .br c k₀ ∧ ∀ x, g x = k₀ x >>= k := by
  rw [observe_bind] at h
  generalize t.observe = o at *
  cases o with
  | ret x => exact .inl ⟨x, rfl, h⟩
  | br _ k₀ => cases h; exact .inr ⟨_, rfl, fun _ => rfl⟩
  | _ => cases h

end BindInv

end CTree
