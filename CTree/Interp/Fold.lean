/- SPDX-License-Identifier: MIT -/
module

public import CTree.Eq.SBisim

/-! Structural event translation and interpretation of choice trees. -/

@[expose] public section
namespace CTree

section Translate
open Coinduction CTree
open ITree (Effect)
universe u v
variable {E F B : Effect.{u}} {X Y I : Type (max u v)}

/-- Renames the events of a tree along `h`, which maps each event of `E` to an event of `F` and
converts its answers back (an `E ~> F` morphism that preserves answers, as in `Subeffect.map`). -/
def translate {X : Type (max u v)} (h : (e : E.I) → (f : F.I) × (F.O f → E.O e)) :
    CTree.{u,v} E B X → CTree.{u,v} F B X
  | .ret x => .ret x
  | .stuck => .stuck
  | .step t => .step (translate h t)
  | .guard t => .guard (translate h t)
  | .vis e k => .vis (h e).1 fun x => translate h (k ((h e).2 x))
  | .br c k => .br c fun x => translate h (k x)
  | .iter i s => .iter i fun j => translate h (s j)

variable (f : (e : E.I) → (e' : F.I) × (F.O e' → E.O e))

@[simp] theorem translate_ret (x : X) : translate f (pure x : CTree E B X) = pure x := rfl
@[simp] theorem translate_stuck : translate f (.stuck : CTree E B X) = .stuck := rfl
@[simp] theorem translate_step (t : CTree E B X) : translate f t.step = (translate f t).step := rfl
@[simp] theorem translate_guard (t : CTree E B X) :
    translate f t.guard = (translate f t).guard := rfl
@[simp] theorem translate_vis (e : E.I) (k : E.O e → CTree E B X) :
    translate f (.vis e k) = .vis (f e).1 fun x => translate f (k ((f e).2 x)) := rfl
@[simp] theorem translate_br (c : B.I) (k : B.O c → CTree E B X) :
    translate f (.br c k) = .br c fun x => translate f (k x) := rfl
@[simp] theorem translate_iter (i : I) (s : I → CTree E B (I ⊕ X)) :
    translate f (.iter i s) = .iter i fun j => translate f (s j) := rfl

theorem translate_map (g : X → Y) (t : CTree E B X) :
    translate f (g <$> t) = g <$> translate f t := by
  change translate f (CTree.map g t) = CTree.map g (translate f t)
  induction t generalizing Y <;> simp only [translate, CTree.map, *]

theorem translate_bind (t : CTree E B X) (k : X → CTree E B Y) :
    translate f (t >>= k) = (translate f t >>= fun x => translate f (k x)) := by
  induction t generalizing Y <;> try rfl
  case step | guard | vis | br => simp only [step_bind, guard_bind, vis_bind, br_bind,
    translate_step, translate_guard, translate_vis, translate_br, *]
  case iter i s ih =>
    simp only [iter_bind, translate_iter, ih]
    congr 1; funext j; congr 1; funext z; cases z with
    | inl => rfl
    | inr x => exact translate_map f Sum.inr (k x)

theorem translate_spin : translate f (CTree.spin : CTree E B X) = CTree.spin := rfl

theorem observe_translate (t : CTree E B X) :
    (translate f t).observe = match t.observe with
      | .ret x => .ret x
      | .stuck => .stuck
      | .step t => .step (translate f t)
      | .guard t => .guard (translate f t)
      | .vis e k => .vis (f e).1 fun x => translate f (k ((f e).2 x))
      | .br c k => .br c fun x => translate f (k x) := by
  induction t <;> try rfl
  case iter X I i s ih =>
    have turn (a : CTree E B (I ⊕ X)) : translate f (a >>= iterK s) =
        (translate f a >>= iterK (fun j => translate f (s j))) := by
      rw [translate_bind]
      congr 1; funext z; cases z <;> rfl
    simp only [translate_iter, CTree.observe, ih i]
    cases (s i).observe with
    | ret z => cases z <;> rfl
    | _ => simp only [observeIter, bind_eq, turn]

theorem translate_equ {t u : CTree E B X} (h : t ≅ u) : translate f t ≅ translate f u := by
  let R (a b : CTree F B X) := ∃ t u : CTree E B X, t ≅ u ∧ a = translate f t ∧ b = translate f u
  have next {t u : CTree E B X} (h : t ≅ u) : R (translate f t) (translate f u) :=
    ⟨_, _, h, rfl, rfl⟩
  refine equ_coind R ?_ _ _ (next h)
  rintro _ _ ⟨t, u, h, rfl, rfl⟩
  rw [observe_translate, observe_translate]
  have ho := equ_unfold.1 h
  generalize t.observe = o, u.observe = p at ho ⊢
  cases ho with
  | ret => exact .ret _
  | stuck => exact .stuck
  | step h => exact .step (next h)
  | guard h => exact .guard (next h)
  | vis e h => exact .vis _ fun y => next (h ((f e).2 y))
  | br c h => exact .br c fun x => next (h x)

/-- How `translate f` relabels a transition (Rocq `translate_label`; a relation because a Lean
event morphism maps answers backwards, `F.O (f e).1 → E.O e`). -/
inductive TranslateLabel : Label.{u,v} E → Label.{u,v} F → Prop
  | tau : TranslateLabel .tau .tau
  | obs (e : E.I) (y : F.O (f e).1) : TranslateLabel (.obs e ((f e).2 y)) (.obs (f e).1 y)
  | val {Y : Type (max u v)} (x : Y) : TranslateLabel (.val x) (.val x)

theorem trans_translate {l : Label.{u,v} E} {l' : Label.{u,v} F} {t t' : CTree E B X}
    (hl : TranslateLabel f l l') (h : trans l t t') :
    trans l' (translate f t) (translate f t') := by
  unfold trans at *
  rw [observe_translate]
  generalize t.observe = o at h ⊢
  induction h generalizing l' with
  | br x _ ih => exact .br x (by rw [observe_translate]; exact ih hl)
  | guard _ ih => exact .guard (by rw [observe_translate]; exact ih hl)
  | step => cases hl; exact .step
  | obs x => cases hl with | obs e y => exact .obs y
  | val => cases hl; exact .val

theorem trans_translate_inv {l' : Label.{u,v} F} {t : CTree E B X} {u' : CTree F B X}
    (h : trans l' (translate f t) u') :
    ∃ l t', TranslateLabel f l l' ∧ trans l t t' ∧ u' = translate f t' := by
  unfold trans at *
  generalize ht : (translate f t).observe = o at h
  induction h generalizing t <;> rw [observe_translate] at ht <;>
    cases he : t.observe <;> rw [he] at ht <;> cases ht
  case br.br ih =>
    obtain ⟨l, t', hl, ht', rfl⟩ := ih rfl
    exact ⟨l, t', hl, .br _ ht', rfl⟩
  case guard.guard ih =>
    obtain ⟨l, t', hl, ht', rfl⟩ := ih rfl
    exact ⟨l, t', hl, .guard ht', rfl⟩
  case step.step t => exact ⟨.tau, t, .tau, .step, rfl⟩
  case obs.vis e k y => exact ⟨_, _, .obs e y, .obs _, rfl⟩
  case val.ret x => exact ⟨.val x, .stuck, .val x, .val, rfl⟩

/-- `translate` preserves strong bisimulation (Rocq instance `translate_sbisim`). -/
theorem translate_sbisim {t u : CTree E B X} (h : t ~ u) : translate f t ~ translate f u := by
  revert t u
  coinduction R _ ih
  intro t u h
  constructor
  · intro l' a' ha
    obtain ⟨l, t', hl, ht', rfl⟩ := trans_translate_inv f ha
    obtain ⟨_, u', hu', htu', rfl⟩ := (sbisim_unfold.1 h).1 l t' ht'
    exact ⟨l', _, trans_translate f hl hu', ih htu', rfl⟩
  · intro l' b' hb
    obtain ⟨l, u', hl, hu', rfl⟩ := trans_translate_inv f hb
    obtain ⟨_, t', ht', htu', rfl⟩ := (sbisim_unfold.1 h).2 l u' hu'
    exact ⟨l', _, trans_translate f hl ht', ih htu', rfl⟩

/-- Lifting loop states does not change the relabelling of events. -/
theorem translate_lift (t : CTree.{u,v} E B X) :
    translate f (lift.{u,v,w} t) = lift (translate f t) := by
  induction t <;> try rfl
  all_goals simp only [lift_step, lift_guard, lift_vis, lift_br, lift_iter, translate_step,
    translate_guard, translate_vis, translate_br, translate_iter, translate_map, *]

end Translate

section interpWith
open Coinduction CTree
open ITree (Effect Subeffect)
universe u v
variable {E F C D : Effect.{u}} [C -< D] {X Y I : Type (max u v)}
variable {A : E.I → Type (max u v)}

/-- Implement events with `h`, guarding the continuation of each handled node. -/
def interpWith (h : (e : E.I) → CTree.{u,v} F D (A e)) (dec : ∀ e, A e → E.O e) {X : Type (max u v)} :
    CTree.{u,v} E C X → CTree.{u,v} F D X
  | .ret r => .ret r
  | .stuck => .stuck
  | .step t => .step (.guard (interpWith h dec t))
  | .guard t => .guard (interpWith h dec t)
  | .vis e k => h e >>= fun x => .guard (interpWith h dec (k (dec e x)))
  | .br c k => .br' c fun x => .guard (interpWith h dec (k x))
  | .iter i s => .iter i fun j => interpWith h dec (s j)

variable (h : (e : E.I) → CTree.{u,v} F D (A e)) (dec : ∀ e, A e → E.O e)

@[simp] theorem interpWith_ret (x : X) : interpWith h dec (pure x : CTree.{u,v} E C X) = pure x := rfl
@[simp] theorem interpWith_stuck : interpWith h dec (.stuck : CTree.{u,v} E C X) = .stuck := rfl
@[simp] theorem interpWith_step (t : CTree.{u,v} E C X) :
    interpWith h dec t.step = .step (.guard (interpWith h dec t)) := rfl
@[simp] theorem interpWith_guard (t : CTree.{u,v} E C X) : interpWith h dec t.guard = .guard (interpWith h dec t) := rfl
@[simp] theorem interpWith_vis (e : E.I) (k : E.O e → CTree.{u,v} E C X) :
    interpWith h dec (.vis e k) = h e >>= fun x => .guard (interpWith h dec (k (dec e x))) := rfl
@[simp] theorem interpWith_br' (c : C.I) (k : C.O c → CTree.{u,v} E C X) :
    interpWith h dec (.br c k) = .br' c fun x => .guard (interpWith h dec (k x)) := rfl
@[simp] theorem interpWith_iter (i : I) (s : I → CTree.{u,v} E C (I ⊕ X)) :
    interpWith h dec (.iter i s) = .iter i fun j => interpWith h dec (s j) := rfl


theorem interpWith_map (f : X → Y) (t : CTree.{u,v} E C X) :
    interpWith h dec (f <$> t) = f <$> interpWith h dec t := by
  induction t generalizing Y <;> try rfl
  all_goals simp only [map_step, map_guard, map_vis, map_br, map_iter, map_bind,
    interpWith_step, interpWith_guard, interpWith_vis, interpWith_br', interpWith_iter, CTree.br', map_br, *]

theorem interpWith_bind (t : CTree.{u,v} E C X) (k : X → CTree.{u,v} E C Y) :
    interpWith h dec (t >>= k) = interpWith h dec t >>= fun x => interpWith h dec (k x) := by
  induction t generalizing Y <;> try rfl
  all_goals simp only [step_bind, guard_bind, vis_bind, br_bind, iter_bind, bind_assoc,
    interpWith_step, interpWith_guard, interpWith_vis, interpWith_br', interpWith_iter, CTree.br', *]
  case iter i s ih =>
    congr 1; funext j; congr 1; funext z; cases z with
    | inl => rfl
    | inr => exact interpWith_map h dec _ _

theorem observe_interpWith (t : CTree.{u,v} E C X) :
    (interpWith h dec t).observe = match t.observe with
      | .ret r => .ret r
      | .stuck => .stuck
      | .step q => .step (.guard (interpWith h dec q))
      | .guard q => .guard (interpWith h dec q)
      | .vis e k => (h e >>= fun x => .guard (interpWith h dec (k (dec e x)))).observe
      | .br c k => .br (Subeffect.map c).1 fun x => .guard (interpWith h dec (k ((Subeffect.map c).2 x))) := by
  induction t <;> try rfl
  case iter X I i s ih =>
    let body := fun j => interpWith h dec (s j)
    have turn (q : CTree.{u,v} E C (I ⊕ X)) :
        interpWith h dec (q >>= iterK s) = interpWith h dec q >>= iterK body := by
      rw [interpWith_bind]; congr 1; funext z; cases z <;> rfl
    rw [interpWith_iter, observe_iter, observe_bind, ih i, observe_iter, observe_bind]
    cases (s i).observe with
    | ret z => cases z <;> rfl
    | vis e k =>
      change (h e >>= fun x => .guard (interpWith h dec (k (dec e x)))).observe.bind (iterK body) =
        (h e >>= fun x => .guard (interpWith h dec (k (dec e x) >>= iterK s))).observe
      rw [← observe_bind, bind_assoc]
      simp only [guard_bind, turn]
    | _ => simp only [CTreeF.bind, turn, guard_bind, body]

theorem interpWith_equ {t u : CTree.{u,v} E C X} (he : t ≅ u) : interpWith h dec t ≅ interpWith h dec u := by
  let R (a b : CTree.{u,v} F D X) := ∃ t u : CTree.{u,v} E C X,
    t ≅ u ∧ a = interpWith h dec t ∧ b = interpWith h dec u
  have next {t u : CTree.{u,v} E C X} (e : t ≅ u) : R (interpWith h dec t) (interpWith h dec u) :=
    ⟨t, u, e, rfl, rfl⟩
  refine equ_coind_upto_bind R ?_ _ _ (next he)
  rintro _ _ ⟨t, u, he, rfl, rfl⟩
  rw [observe_interpWith, observe_interpWith]
  have he := equ_unfold.1 he
  generalize t.observe = o, u.observe = p at he ⊢
  cases he with
  | ret r => exact .ret r
  | stuck => exact .stuck
  | guard e => exact .guard (.of_rel (next e))
  | step e => exact .step (.of_rel (next (guard_equ e)))
  | vis e hk => exact EqF.bind_guard (h e) _ _ fun x => next (hk (dec e x))
  | br c hk => exact .br _ fun x => .of_rel (next (guard_equ (hk ((Subeffect.map c).2 x))))

end interpWith

section interpLaws
universe u
open CTree
open ITree (Effect Subeffect)
variable {E F C D : Effect.{u}} [C -< D] {X Y I : Type u}

/-- Implement events with `h`, guarding the continuation of each handled node. -/
def interp (h : (e : E.I) → CTree.{u,0} F D (E.O e)) {X : Type u} (t : CTree.{u,0} E C X) : CTree.{u,0} F D X :=
  interpWith h (fun _ => id) t

variable (h : (e : E.I) → CTree.{u,0} F D (E.O e))

@[simp] theorem interp_ret (x : X) : interp h (pure x : CTree.{u,0} E C X) = pure x := rfl
@[simp] theorem interp_stuck : interp h (.stuck : CTree.{u,0} E C X) = .stuck := rfl
@[simp] theorem interp_step (t : CTree.{u,0} E C X) :
    interp h t.step = .step (.guard (interp h t)) := rfl
@[simp] theorem interp_guard (t : CTree.{u,0} E C X) : interp h t.guard = .guard (interp h t) := rfl
@[simp] theorem interp_vis (e : E.I) (k : E.O e → CTree.{u,0} E C X) :
    interp h (.vis e k) = h e >>= fun x => .guard (interp h (k x)) := rfl
@[simp] theorem interp_br' (c : C.I) (k : C.O c → CTree.{u,0} E C X) :
    interp h (.br c k) = .br' c fun x => .guard (interp h (k x)) := rfl
@[simp] theorem interp_iter (i : I) (s : I → CTree.{u,0} E C (I ⊕ X)) :
    interp h (.iter i s) = .iter i fun j => interp h (s j) := rfl

theorem interp_br (c : C.I) (k : C.O c → CTree.{u,0} E C X) :
    interp h (.br c k) = CTree.branch' C c >>= fun x => .guard (interp h (k x)) := rfl
@[simp] theorem interp_trigger (e : E.I) : interp h (CTree.trigger (B := C) e) =
    h e >>= fun x => .guard (pure x) := rfl

theorem interp_map (f : X → Y) (t : CTree.{u,0} E C X) :
    interp h (f <$> t) = f <$> interp h t :=
  interpWith_map h (fun _ => id) f t

theorem interp_bind (t : CTree.{u,0} E C X) (k : X → CTree.{u,0} E C Y) :
    interp h (t >>= k) = interp h t >>= fun x => interp h (k x) :=
  interpWith_bind h (fun _ => id) t k

theorem observe_interp (t : CTree.{u,0} E C X) :
    (interp h t).observe = match t.observe with
      | .ret r => .ret r
      | .stuck => .stuck
      | .step q => .step (.guard (interp h q))
      | .guard q => .guard (interp h q)
      | .vis e k => (h e >>= fun x => .guard (interp h (k x))).observe
      | .br c k => .br (Subeffect.map c).1 fun x => .guard (interp h (k ((Subeffect.map c).2 x))) :=
  observe_interpWith h (fun _ => id) t

theorem interp_equ {t u : CTree.{u,0} E C X} (he : t ≅ u) : interp h t ≅ interp h u :=
  interpWith_equ h (fun _ => id) he

end interpLaws

section interpLLaws
universe u v
open CTree
open ITree (Effect Subeffect)
variable {E F C D : Effect.{u}} [C -< D] {X Y I : Type (max u v)}

/-- Run a small handler in a native-result tree. -/
def interpL (h : (e : E.I) → CTree.{u,0} F D (E.O e)) {X : Type (max u v)} (t : CTree.{u,v} E C X) : CTree.{u,v} F D X :=
  interpWith (fun e => lift.{u,0,v} (h e)) (fun _ => ULift.down) t

variable (h : (e : E.I) → CTree.{u,0} F D (E.O e))

@[simp] theorem interpL_ret (x : X) : interpL h (pure x : CTree.{u,v} E C X) = pure x := rfl
@[simp] theorem interpL_stuck : interpL h (.stuck : CTree.{u,v} E C X) = .stuck := rfl
@[simp] theorem interpL_step (t : CTree.{u,v} E C X) :
    interpL h t.step = .step (.guard (interpL h t)) := rfl
@[simp] theorem interpL_guard (t : CTree.{u,v} E C X) : interpL h t.guard = .guard (interpL h t) := rfl
@[simp] theorem interpL_vis (e : E.I) (k : E.O e → CTree.{u,v} E C X) :
    interpL h (.vis e k) = lift (h e) >>= fun x => .guard (interpL h (k x.down)) := rfl
@[simp] theorem interpL_br' (c : C.I) (k : C.O c → CTree.{u,v} E C X) :
    interpL h (.br c k) = .br' c fun x => .guard (interpL h (k x)) := rfl
@[simp] theorem interpL_iter (i : I) (s : I → CTree.{u,v} E C (I ⊕ X)) :
    interpL h (.iter i s) = .iter i fun j => interpL h (s j) := rfl

theorem interpL_map (f : X → Y) (t : CTree.{u,v} E C X) :
    interpL h (f <$> t) = f <$> interpL h t :=
  interpWith_map (fun e => lift.{u,0,v} (h e)) (fun _ => ULift.down) f t

theorem interpL_bind (t : CTree.{u,v} E C X) (k : X → CTree.{u,v} E C Y) :
    interpL h (t >>= k) = interpL h t >>= fun x => interpL h (k x) :=
  interpWith_bind (fun e => lift.{u,0,v} (h e)) (fun _ => ULift.down) t k

theorem observe_interpL (t : CTree.{u,v} E C X) :
    (interpL h t).observe = match t.observe with
      | .ret r => .ret r
      | .stuck => .stuck
      | .step q => .step (.guard (interpL h q))
      | .guard q => .guard (interpL h q)
      | .vis e k => (lift (h e) >>= fun x => .guard (interpL h (k x.down))).observe
      | .br c k => .br (Subeffect.map c).1 fun x => .guard (interpL h (k ((Subeffect.map c).2 x))) :=
  observe_interpWith (fun e => lift.{u,0,v} (h e)) (fun _ => ULift.down) t

theorem interpL_observe_eq {t u : CTree.{u,v} E C X} (ht : t.observe = u.observe) :
    (interpL h t).observe = (interpL h u).observe := by
  rw [observe_interpL, observe_interpL, ht]

theorem interpL_equ {t u : CTree.{u,v} E C X} (he : t ≅ u) : interpL h t ≅ interpL h u :=
  interpWith_equ (fun e => lift.{u,0,v} (h e)) (fun _ => ULift.down) he

end interpLLaws

section interpStateWith
open Coinduction CTree
open ITree (Effect Subeffect)
universe u v
variable {E F C D : Effect.{u}} [C -< D] {X Y I : Type (max u v)}
variable {S : Type u} {A : E.I → Type (max u v)}

/-- Interpret events in state, threading the latest state through each loop back edge. -/
def interpStateWith (h : (e : E.I) → S → CTree.{u,v} F D (A e)) (dec : ∀ e, A e → E.O e × S) {X : Type (max u v)} :
    CTree.{u,v} E C X → S → CTree.{u,v} F D (X × S)
  | .ret r => fun s => .ret (r, s)
  | .stuck => fun _ => .stuck
  | .step t => fun s => .step (.guard (interpStateWith h dec t s))
  | .guard t => fun s => .guard (interpStateWith h dec t s)
  | .vis e k => fun s => h e s >>= fun a =>
      let p := dec e a
      .guard (interpStateWith h dec (k p.1) p.2)
  | .br c k => fun s => .br' (B₁ := C) c fun x => .guard (interpStateWith h dec (k x) s)
  | .iter i st => fun s => .iter (i, s) fun p =>
      (fun q => Sum.elim (fun j => .inl (j, q.2)) (fun r => .inr (r, q.2)) q.1) <$>
        interpStateWith h dec (st p.1) p.2

variable (h : (e : E.I) → S → CTree.{u,v} F D (A e)) (dec : ∀ e, A e → E.O e × S)

@[simp] theorem interpStateWith_ret (r : X) (s : S) :
    interpStateWith h dec (pure r : CTree.{u,v} E C X) s = pure (r, s) := rfl

@[simp] theorem interpStateWith_stuck (s : S) :
    interpStateWith h dec (.stuck : CTree.{u,v} E C X) s = .stuck := rfl

@[simp] theorem interpStateWith_step (t : CTree.{u,v} E C X) (s : S) :
    interpStateWith h dec (.step t) s = .step (.guard (interpStateWith h dec t s)) := rfl

@[simp] theorem interpStateWith_guard (t : CTree.{u,v} E C X) (s : S) :
    interpStateWith h dec (.guard t) s = .guard (interpStateWith h dec t s) := rfl

@[simp] theorem interpStateWith_vis (e : E.I) (k : E.O e → CTree.{u,v} E C X) (s : S) :
    interpStateWith h dec (.vis e k) s = h e s >>= fun a => .guard (interpStateWith h dec (k (dec e a).1) (dec e a).2) := rfl

@[simp] theorem interpStateWith_br (c : C.I) (k : C.O c → CTree.{u,v} E C X) (s : S) :
    interpStateWith h dec (.br c k) s =
      .br' (B₁ := C) c fun x => .guard (interpStateWith h dec (k x) s) := rfl

@[simp] theorem interpStateWith_iter (i : I) (st : I → CTree.{u,v} E C (I ⊕ X)) (s : S) :
    interpStateWith h dec (.iter i st) s = .iter (i, s) fun p =>
      (fun q => Sum.elim (fun j => .inl (j, q.2)) (fun r => .inr (r, q.2)) q.1) <$>
        interpStateWith h dec (st p.1) p.2 := rfl


theorem interpStateWith_map (f : X → Y) (t : CTree.{u,v} E C X) (s : S) :
    interpStateWith h dec (f <$> t) s = (fun p => (f p.1, p.2)) <$> interpStateWith h dec t s := by
  induction t generalizing Y s <;> try rfl
  case step | guard | vis | br =>
    simp only [map_step, map_guard, map_vis, map_br, interpStateWith_step, interpStateWith_guard,
      interpStateWith_vis, interpStateWith_br, CTree.br', map_br, map_guard, map_bind, *]
  case iter i st ih =>
    simp only [map_iter, interpStateWith_iter, ih, map_map]
    congr 1; funext p; congr 1; funext ⟨z, s'⟩; cases z <;> rfl

theorem interpStateWith_bind (t : CTree.{u,v} E C X) (k : X → CTree.{u,v} E C Y) (s : S) :
    interpStateWith h dec (t >>= k) s = interpStateWith h dec t s >>= fun xs => interpStateWith h dec (k xs.1) xs.2 := by
  induction t generalizing Y s <;> try rfl
  case step | guard | vis | br =>
    simp only [step_bind, guard_bind, vis_bind, br_bind, interpStateWith_step, interpStateWith_guard,
      interpStateWith_vis, interpStateWith_br, CTree.br', br_bind, guard_bind, bind_assoc, *]
  case iter i st ih =>
    simp only [iter_bind, interpStateWith_iter, ih, map_bind, bind_map]
    congr 1; funext p; congr 1; funext ⟨z, s'⟩; cases z with
    | inl => rfl
    | inr => simp only [Function.comp_apply, Sum.elim_inr, bindK, map_eq, interpStateWith_map, map_map]; rfl

theorem interpStateWith_unfold_iter (st : I → CTree.{u,v} E C (I ⊕ X)) (i : I) (s : S) :
    interpStateWith h dec (.iter i st) s ≅ interpStateWith h dec (st i) s >>= fun
      | (.inl j, s') => .guard (interpStateWith h dec (.iter j st) s')
      | (.inr x, s') => pure (x, s') := by
  apply equ_of_observe_eq
  rw [interpStateWith_iter, observe_iter, bind_map]
  congr 2; funext ⟨z, s'⟩; cases z <;> rfl

theorem observe_interpStateWith (t : CTree.{u,v} E C X) (s : S) :
    (interpStateWith h dec t s).observe = match t.observe with
      | .ret r => .ret (r, s)
      | .stuck => .stuck
      | .step t => .step (.guard (interpStateWith h dec t s))
      | .guard t => .guard (interpStateWith h dec t s)
      | .vis e k => (h e s >>= fun a => .guard (interpStateWith h dec (k (dec e a).1) (dec e a).2)).observe
      | .br c k => .br (Subeffect.map (E₂ := D) c).1 fun x =>
          .guard (interpStateWith h dec (k ((Subeffect.map (E₂ := D) c).2 x)) s) := by
  induction t generalizing s <;> try rfl
  case iter X J i st ih =>
    let dispatch (q : (J ⊕ X) × S) := Sum.elim (fun j => Sum.inl (j, q.2))
      (fun r => Sum.inr (r, q.2)) q.1
    let body := fun p : J × S => dispatch <$> interpStateWith h dec (st p.1) p.2
    let go := fun q : (J ⊕ X) × S => interpStateWith h dec (iterK st q.1) q.2
    have next : iterK body ∘ dispatch = go := by
      funext ⟨z, s'⟩; cases z <;> rfl
    change (iter (i, s) body).observe = _
    rw [observe_iter]
    change ((dispatch <$> interpStateWith h dec (st i) s) >>= iterK body).observe = _
    rw [bind_map, next, observe_bind, ih i]
    rw [show (iter i st).observe = observeIter st (st i).observe from rfl]
    cases (st i).observe with
    | ret z => cases z <;> rfl
    | vis e k =>
      change (h e s >>= fun a => .guard (interpStateWith h dec (k (dec e a).1) (dec e a).2)).observe.bind go = _
      rw [← observe_bind, bind_assoc]
      simp only [guard_bind, observeIter, bind_eq, interpStateWith_bind, go]
    | _ => simp only [CTreeF.bind, observeIter, bind_eq, guard_bind, interpStateWith_bind, go]

theorem interpStateWith_equ {t t' : CTree.{u,v} E C X} (ht : t ≅ t') (s : S) :
    interpStateWith h dec t s ≅ interpStateWith h dec t' s := by
  let R (a b : CTree.{u,v} F D (X × S)) := ∃ (t t' : CTree.{u,v} E C X) (s : S),
    t ≅ t' ∧ a = interpStateWith h dec t s ∧ b = interpStateWith h dec t' s
  have next {t u : CTree.{u,v} E C X} (ht : t ≅ u) (s : S) :
      R (interpStateWith h dec t s) (interpStateWith h dec u s) := ⟨_, _, s, ht, rfl, rfl⟩
  refine equ_coind_upto_bind R ?_ _ _ (next ht s)
  rintro _ _ ⟨t, u, s, ht, rfl, rfl⟩
  rw [observe_interpStateWith, observe_interpStateWith]
  have ho := equ_unfold.1 ht
  generalize t.observe = o, u.observe = p at ho ⊢
  cases ho with
  | ret r => exact .ret (r, s)
  | stuck => exact .stuck
  | step ht => exact .step (BindClos.of_rel (next (guard_equ ht) s))
  | guard ht => exact .guard (BindClos.of_rel (next ht s))
  | vis e hk => exact EqF.bind_guard (h e s) _ _ fun a => next (hk (dec e a).1) (dec e a).2
  | br c hk => exact .br _ fun x =>
      BindClos.of_rel (next (guard_equ (hk ((Subeffect.map (E₂ := D) c).2 x))) s)

end interpStateWith

section interp_stateLaws
universe u
open CTree
open ITree (Effect Subeffect)
variable {E F C D : Effect.{u}} [C -< D] {S : Type u} {X Y I : Type u}

/-- Interpret events in state, threading the latest state through each loop back edge. -/
def interp_state (h : (e : E.I) → StateT S (CTree.{u,0} F D) (E.O e)) {X : Type u} (t : CTree.{u,0} E C X) : StateT S (CTree.{u,0} F D) X :=
  interpStateWith h (fun _ => id) t

variable (h : (e : E.I) → StateT S (CTree.{u,0} F D) (E.O e))

@[simp] theorem interp_state_ret (r : X) (s : S) :
    interp_state h (pure r : CTree E C X) s = pure (r, s) := rfl

@[simp] theorem interp_state_stuck (s : S) :
    interp_state h (.stuck : CTree E C X) s = .stuck := rfl

@[simp] theorem interp_state_step (t : CTree E C X) (s : S) :
    interp_state h (.step t) s = .step (.guard (interp_state h t s)) := rfl

@[simp] theorem interp_state_guard (t : CTree E C X) (s : S) :
    interp_state h (.guard t) s = .guard (interp_state h t s) := rfl

@[simp] theorem interp_state_vis (e : E.I) (k : E.O e → CTree E C X) (s : S) :
    interp_state h (.vis e k) s = h e s >>= fun xs => .guard (interp_state h (k xs.1) xs.2) := rfl

@[simp] theorem interp_state_br (c : C.I) (k : C.O c → CTree E C X) (s : S) :
    interp_state h (.br c k) s =
      CTree.branch' C c >>= fun x => .guard (interp_state h (k x) s) := rfl

@[simp] theorem interp_state_iter (i : I) (st : I → CTree E C (I ⊕ X)) (s : S) :
    interp_state h (.iter i st) s = .iter (i, s) fun p =>
      (fun q => Sum.elim (fun j => .inl (j, q.2)) (fun r => .inr (r, q.2)) q.1) <$>
        interp_state h (st p.1) p.2 := rfl

@[simp] theorem interp_state_trigger (e : E.I) (s : S) :
    interp_state h (CTree.trigger e : CTree E C (E.O e)) s =
      h e s >>= fun xs => .guard (pure xs) := rfl

theorem interp_state_map (f : X → Y) (t : CTree E C X) (s : S) :
    interp_state h (f <$> t) s = (fun p => (f p.1, p.2)) <$> interp_state h t s :=
  interpStateWith_map h (fun _ => id) f t s

theorem interp_state_bind (t : CTree E C X) (k : X → CTree E C Y) (s : S) :
    interp_state h (t >>= k) s = interp_state h t s >>= fun xs => interp_state h (k xs.1) xs.2 :=
  interpStateWith_bind h (fun _ => id) t k s

set_option smartUnfolding false in
theorem interp_state_unfold_iter (st : I → CTree E C (I ⊕ X)) (i : I) (s : S) :
    interp_state h (.iter i st) s ≅ interp_state h (st i) s >>= fun
      | (.inl j, s') => .guard (interp_state h (.iter j st) s')
      | (.inr x, s') => pure (x, s') :=
  interpStateWith_unfold_iter h (fun _ => id) st i s

theorem observe_interp_state (t : CTree E C X) (s : S) :
    (interp_state h t s).observe = match t.observe with
      | .ret r => .ret (r, s)
      | .stuck => .stuck
      | .step t => .step (.guard (interp_state h t s))
      | .guard t => .guard (interp_state h t s)
      | .vis e k => (h e s >>= fun xs => .guard (interp_state h (k xs.1) xs.2)).observe
      | .br c k => .br (Subeffect.map (E₂ := D) c).1 fun x =>
          .guard (interp_state h (k ((Subeffect.map (E₂ := D) c).2 x)) s) :=
  observe_interpStateWith h (fun _ => id) t s

theorem interp_state_equ {t t' : CTree E C X} (ht : t ≅ t') (s : S) :
    interp_state h t s ≅ interp_state h t' s :=
  interpStateWith_equ h (fun _ => id) ht s

end interp_stateLaws

section interp_stateLLaws
universe u v
open CTree
open ITree (Effect Subeffect)
variable {E F C D : Effect.{u}} [C -< D] {S : Type u} {X Y I : Type (max u v)}

/-- Run a small state handler in a native-result tree. -/
def interp_stateL (h : (e : E.I) → StateT S (CTree.{u,0} F D) (E.O e)) {X : Type (max u v)} (t : CTree.{u,v} E C X) : S → CTree.{u,v} F D (X × S) :=
  interpStateWith (fun e s => lift.{u,0,v} (h e s)) (fun _ => ULift.down) t

variable (h : (e : E.I) → StateT S (CTree.{u,0} F D) (E.O e))

@[simp] theorem interp_stateL_ret (r : X) (s : S) :
    interp_stateL h (pure r : CTree.{u,v} E C X) s = pure (r, s) := rfl

@[simp] theorem interp_stateL_stuck (s : S) :
    interp_stateL h (.stuck : CTree.{u,v} E C X) s = .stuck := rfl

@[simp] theorem interp_stateL_step (t : CTree.{u,v} E C X) (s : S) :
    interp_stateL h (.step t) s = .step (.guard (interp_stateL h t s)) := rfl

@[simp] theorem interp_stateL_guard (t : CTree.{u,v} E C X) (s : S) :
    interp_stateL h (.guard t) s = .guard (interp_stateL h t s) := rfl

@[simp] theorem interp_stateL_vis (e : E.I) (k : E.O e → CTree.{u,v} E C X) (s : S) :
    interp_stateL h (.vis e k) s = lift (h e s) >>= fun xs => .guard (interp_stateL h (k xs.down.1) xs.down.2) := rfl

@[simp] theorem interp_stateL_br (c : C.I) (k : C.O c → CTree.{u,v} E C X) (s : S) :
    interp_stateL h (.br c k) s =
      .br' (B₁ := C) c fun x => .guard (interp_stateL h (k x) s) := rfl

@[simp] theorem interp_stateL_iter (i : I) (st : I → CTree.{u,v} E C (I ⊕ X)) (s : S) :
    interp_stateL h (.iter i st) s = .iter (i, s) fun p =>
      (fun q => Sum.elim (fun j => .inl (j, q.2)) (fun r => .inr (r, q.2)) q.1) <$>
        interp_stateL h (st p.1) p.2 := rfl

theorem interp_stateL_map (f : X → Y) (t : CTree.{u,v} E C X) (s : S) :
    interp_stateL h (f <$> t) s = (fun p => (f p.1, p.2)) <$> interp_stateL h t s :=
  interpStateWith_map (fun e s => lift.{u,0,v} (h e s)) (fun _ => ULift.down) f t s

theorem interp_stateL_bind (t : CTree.{u,v} E C X) (k : X → CTree.{u,v} E C Y) (s : S) :
    interp_stateL h (t >>= k) s = interp_stateL h t s >>= fun xs => interp_stateL h (k xs.1) xs.2 :=
  interpStateWith_bind (fun e s => lift.{u,0,v} (h e s)) (fun _ => ULift.down) t k s

set_option smartUnfolding false in
theorem interp_stateL_unfold_iter (st : I → CTree.{u,v} E C (I ⊕ X)) (i : I) (s : S) :
    interp_stateL h (.iter i st) s ≅ interp_stateL h (st i) s >>= fun
      | (.inl j, s') => .guard (interp_stateL h (.iter j st) s')
      | (.inr x, s') => pure (x, s') :=
  interpStateWith_unfold_iter (fun e s => lift.{u,0,v} (h e s)) (fun _ => ULift.down) st i s

theorem observe_interp_stateL (t : CTree.{u,v} E C X) (s : S) :
    (interp_stateL h t s).observe = match t.observe with
      | .ret r => .ret (r, s)
      | .stuck => .stuck
      | .step t => .step (.guard (interp_stateL h t s))
      | .guard t => .guard (interp_stateL h t s)
      | .vis e k => (lift (h e s) >>= fun xs => .guard (interp_stateL h (k xs.down.1) xs.down.2)).observe
      | .br c k => .br (Subeffect.map (E₂ := D) c).1 fun x =>
          .guard (interp_stateL h (k ((Subeffect.map (E₂ := D) c).2 x)) s) :=
  observe_interpStateWith (fun e s => lift.{u,0,v} (h e s)) (fun _ => ULift.down) t s

theorem interp_stateL_observe_eq {t u : CTree.{u,v} E C X} (ht : t.observe = u.observe) (s : S) :
    (interp_stateL h t s).observe = (interp_stateL h u s).observe := by
  rw [observe_interp_stateL, observe_interp_stateL, ht]

theorem interp_stateL_equ {t t' : CTree.{u,v} E C X} (ht : t ≅ t') (s : S) :
    interp_stateL h t s ≅ interp_stateL h t' s :=
  interpStateWith_equ (fun e s => lift.{u,0,v} (h e s)) (fun _ => ULift.down) ht s

end interp_stateLLaws
end CTree
