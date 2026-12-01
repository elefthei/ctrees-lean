/- SPDX-License-Identifier: MIT -/
module

public import Logic.Yield.Policy
public import Logic.Yield.SBisimAlign
public import Logic.Interp.Refine

/-!
# The round-robin instance of the policy runner

`interp_schedule_rr` is `interp_schedule_fair rr_scheduler`, so every node equation is the generic
`interp_schedule_fair_*` one; only selection is RR-specific: a single alternative, logged as
`.inr (slot_index (rr_pick n m))`. Also: round-robin branch refinement preserves guard alignment
(← `CTree/Interp/Yield/RoundRobin.v`).
-/

@[expose] public section
namespace Tisl.Yield
open CTree CTree.FixedPoint
open Event (Effect)

/-- The round-robin runner: the `rr_scheduler` instance of the event-only policy runner. -/
abbrev interp_schedule_rr {E : Effect.{0}} {W Sg : Type}
    (h : (e : E.I) → StateT Sg (ctreeW.{0,0} W Bn) (E.O e)) (n : Nat) (ts : Pool E Bn n)
    (focus : Option (Fin n)) (m : Nat) (σ : Sg) : ctreeW.{0,1} (W ⊕ Nat) Bn (PUnit.{2} × Sg) :=
  interp_schedule_fair rr_scheduler h n ts focus m σ

section RoundRobinInterpretation
variable {E : Effect.{0}} {W Sg : Type} (h : (e : E.I) → StateT Sg (ctreeW.{0,0} W Bn) (E.O e))

theorem interp_schedule_rr_equ (n : Nat) (ts ts' : Pool E Bn n) (focus : Option (Fin n))
    (m : Nat) (σ : Sg) (hts : pool_equ ts ts') :
    interp_schedule_rr h n ts focus m σ = interp_schedule_rr h n ts' focus m σ :=
  interp_schedule_fair_equ rr_scheduler h n ts ts' focus m σ hts

theorem interp_schedule_rr_empty (ts : Pool E Bn 0) (m : Nat) (σ : Sg) :
    interp_schedule_rr h 0 ts none m σ ~ (pure (⟨⟩, σ) : ctreeW.{0,1} (W ⊕ Nat) Bn (PUnit.{2} × Sg)) :=
  interp_schedule_fair_empty rr_scheduler h ts m σ

theorem interp_schedule_rr_ret (n : Nat) (ts : Pool E Bn (n + 1)) (i : Fin (n + 1)) (m : Nat)
    (σ : Sg) (hobs : ts[i].observe = .ret ⟨⟩) :
    interp_schedule_rr h (n + 1) ts (some i) m σ ~
      interp_schedule_rr h n (ts.eraseIdx i) none m σ :=
  interp_schedule_fair_ret rr_scheduler h n ts i m σ hobs

theorem interp_schedule_rr_guard (n : Nat) (ts : Pool E Bn (n + 1)) (i : Fin (n + 1))
    (t : Thread E Bn) (m : Nat) (σ : Sg) (hobs : ts[i].observe = .guard t) :
    interp_schedule_rr h (n + 1) ts (some i) m σ ~
      interp_schedule_rr h (n + 1) (ts.set i t) (some i) m σ :=
  interp_schedule_fair_guard rr_scheduler h n ts i t m σ hobs

theorem interp_schedule_rr_step (n : Nat) (ts : Pool E Bn (n + 1)) (i : Fin (n + 1))
    (t : Thread E Bn) (m : Nat) (σ : Sg) (hobs : ts[i].observe = .step t) :
    interp_schedule_rr h (n + 1) ts (some i) m σ ~
      .step (interp_schedule_rr h (n + 1) (ts.set i t) (some i) m σ) :=
  interp_schedule_fair_step rr_scheduler h n ts i t m σ hobs

theorem interp_schedule_rr_br (n : Nat) (ts : Pool E Bn (n + 1)) (i : Fin (n + 1))
    {c : Bn.I} (k : Bn.O c → Thread E Bn) (m : Nat) (σ : Sg) (hobs : ts[i].observe = .br c k) :
    interp_schedule_rr h (n + 1) ts (some i) m σ ~
      .br c fun x => interp_schedule_rr h (n + 1) (ts.set i (k x)) (some i) m σ :=
  sbisim_trans (equ_sbisim (interp_schedule_fair_br rr_scheduler h n ts i k m σ hobs))
    (sb_br_id c _ _ fun _ => guards_sbisim 2 _)

theorem interp_schedule_rr_yield (n : Nat) (ts : Pool E Bn (n + 1)) (i : Fin (n + 1))
    (k : PUnit → Thread E Bn) (m : Nat) (σ : Sg) (hobs : ts[i].observe = .vis (.inl ⟨⟩) k) :
    interp_schedule_rr h (n + 1) ts (some i) m σ ~
      interp_schedule_rr h (n + 1) (ts.set i (k ⟨⟩)) none m σ :=
  interp_schedule_fair_yield rr_scheduler h n ts i k m σ hobs

theorem interp_schedule_rr_fork (n : Nat) (ts : Pool E Bn (n + 1)) (i : Fin (n + 1))
    (k : Bool → Thread E Bn) (m : Nat) (σ : Sg) (hobs : ts[i].observe = .vis (.inr (.inl ⟨⟩)) k) :
    interp_schedule_rr h (n + 1) ts (some i) m σ ~
      interp_schedule_rr h (n + 2) (Vector.cons (k true) (ts.set i (k false))) (some i.succ) m σ :=
  interp_schedule_fair_fork rr_scheduler h n ts i k m σ hobs

theorem interp_schedule_rr_user (n : Nat) (ts : Pool E Bn (n + 1)) (i : Fin (n + 1))
    (e : E.I) (k : E.O e → Thread E Bn) (m : Nat) (σ : Sg)
    (hobs : ts[i].observe = .vis (.inr (.inr e)) k) :
    interp_schedule_rr h (n + 1) ts (some i) m σ ~
      (CTree.lift (translate relabel_log (h e σ)) >>= fun p =>
        interp_schedule_rr h (n + 1) (ts.set i (k p.down.1)) (some i) m p.down.2) :=
  interp_schedule_fair_user rr_scheduler h n ts i e k m σ hobs

theorem interp_schedule_rr_stuck (n : Nat) (ts : Pool E Bn (n + 1)) (i : Fin (n + 1)) (m : Nat)
    (σ : Sg) (hstuck : ts[i] = .stuck) :
    interp_schedule_rr h (n + 1) ts (some i) m σ ≅ .stuck :=
  interp_schedule_fair_stuck rr_scheduler h n ts i m σ hstuck

theorem interp_schedule_rr_user_bind (n : Nat) (ts : Pool E Bn (n + 1)) (i : Fin (n + 1))
    (t : Thread E Bn) (e : E.I) (k : E.O e → Thread E Bn) (m : Nat) (σ : Sg)
    (hnode : t = .vis (.inr (.inr e)) k) :
    interp_schedule_rr h (n + 1) (ts.set i t) (some i) m σ ~
      (CTree.lift (translate relabel_log (h e σ)) >>= fun p =>
        interp_schedule_rr h (n + 1) (ts.set i (k p.down.1)) (some i) m p.down.2) :=
  interp_schedule_fair_user_bind rr_scheduler h n ts i t e k m σ hnode

theorem interp_schedule_rr_select_observe (n : Nat) (ts : Pool E Bn (n + 1)) (m : Nat) (σ : Sg) :
    (interp_schedule_rr h (n + 1) ts none m σ).observe =
      .vis (E := writerE (W ⊕ Nat)) (.inr (slot_index (rr_pick n m))) fun _ =>
        guards 2 (interp_schedule_rr h (n + 1) ts (some (rr_pick n m)) (m + 1) σ) :=
  interp_schedule_fair_select_observe rr_scheduler h n ts m σ

/-- The scheduling point: one logged pick, then the focused pool. -/
theorem interp_schedule_rr_select_exact (n : Nat) (ts : Pool E Bn (n + 1)) (m : Nat) (σ : Sg) :
    interp_schedule_rr h (n + 1) ts none m σ ≅
      .vis (E := writerE (W ⊕ Nat)) (.inr (slot_index (rr_pick n m))) fun _ =>
        guards 2 (interp_schedule_rr h (n + 1) ts (some (rr_pick n m)) (m + 1) σ) :=
  equ_of_observe_eq (interp_schedule_rr_select_observe h n ts m σ)

/-- The scheduling point: the round-robin pick is one logged event. -/
theorem interp_schedule_rr_select (n : Nat) (ts : Pool E Bn (n + 1)) (m : Nat) (σ : Sg) :
    interp_schedule_rr h (n + 1) ts none m σ ~
      .vis (E := writerE (W ⊕ Nat)) (.inr (slot_index (rr_pick n m))) fun _ =>
        interp_schedule_rr h (n + 1) ts (some (rr_pick n m)) (m + 1) σ :=
  interp_schedule_fair_select rr_scheduler h n ts m σ

theorem interp_schedule_rr_guard_equ (n : Nat) (ts us : Pool E Bn n) (focus : Option (Fin n))
    (m : Nat) (σ : Sg) (hp : pool_guard_equ ts us) :
    interp_schedule_rr h n ts focus m σ ~ interp_schedule_rr h n us focus m σ :=
  interp_schedule_fair_guard_equ rr_scheduler h n ts us focus m σ hp

end RoundRobinInterpretation

/-! ## Round-robin refinement preserves guard alignment -/

section RoundRobinAlign
variable {E : Effect.{e}} {X : Type (max e v)}

theorem refine_rr_equ {t u : CTree.{e,v} E Bn X} (c : Nat) (h : t ≅ u) :
    refine_rr t c ≅ refine_rr u c := by
  let R (a b : CTree.{e,max e v + 1} E Bn (ULift.{max e v + 1} (X × Nat))) :=
    ∃ (t u : CTree.{e,v} E Bn X) (c : Nat), t ≅ u ∧
      ((a = refine_rr t c ∧ b = refine_rr u c) ∨
       (a = .guard (refine_rr t c) ∧ b = .guard (refine_rr u c)))
  have root {t u : CTree.{e,v} E Bn X} (h : t ≅ u) (c) : R (refine_rr t c) (refine_rr u c) :=
    ⟨t, u, c, h, .inl ⟨rfl, rfl⟩⟩
  have guarded {t u : CTree.{e,v} E Bn X} (h : t ≅ u) (c) :
      R (.guard (refine_rr t c)) (.guard (refine_rr u c)) := ⟨t, u, c, h, .inr ⟨rfl, rfl⟩⟩
  refine equ_coind R ?_ _ _ (root h c)
  rintro _ _ ⟨t, u, c, h, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
  · rw [observe_refine_rr, observe_refine_rr]
    have ho := equ_unfold.1 h
    generalize t.observe = ot, u.observe = ou at ho ⊢
    cases ho with
    | ret => exact .ret _
    | stuck => exact .stuck
    | guard h => exact .guard (root h c)
    | step h => exact .step (guarded h c)
    | vis e h => exact .vis e fun x => guarded (h x) c
    | br b h =>
      rcases b with ⟨_ | n⟩
      · exact .stuck
      · exact .guard (root (h ⟨rr_pick n c⟩) (c + 1))
  · exact .guard (root h c)

theorem refine_rr_guards (n : Nat) (t : CTree.{e,v} E Bn X) (c : Nat) :
    refine_rr (guards n t) c ≅ guards n (refine_rr t c) := by
  induction n with
  | zero => exact equ_refl _
  | succ n ih =>
    exact equ_trans (equ_of_observe_eq (by rw [observe_refine_rr]; rfl)) (CTree.guard_equ ih)

/-- Guarded results of refining aligned inputs from a common cursor. -/
def rr_rel (T U : CTree.{e,max e v + 1} E Bn (ULift.{max e v + 1} (X × Nat))) : Prop :=
  ∃ (n m : Nat) (t u : CTree.{e,v} E Bn X) (c : Nat), galigned t u ∧
    T ≅ guards n (refine_rr t c) ∧ U ≅ guards m (refine_rr u c)

theorem rr_rel_step (T U : CTree.{e,max e v + 1} E Bn (ULift.{max e v + 1} (X × Nat)))
    (h : rr_rel.{e,v} T U) : GalignF rr_rel.{e,v} T U := by
  obtain ⟨n, m, t, u, c, ha, hT, hU⟩ := h
  have head {P} {t w : CTree.{e,v} E Bn X} {n a}
      (hp : P ≅ guards n (refine_rr t c)) (hw : t ≅ guards a w) :
      P ≅ guards (n + a) (refine_rr w c) := by
    rw [guards_add]
    exact equ_trans hp (guards_equ n _ _ (equ_trans (refine_rr_equ c hw) (refine_rr_guards a w c)))
  have node {P} {t w : CTree.{e,v} E Bn X} {n a}
      (hp : P ≅ guards n (refine_rr t c)) (hw : t ≅ guards a w) :
      P ≅ guards (n + a) (refine_rr w c).observe.toTree :=
    equ_trans (head hp hw) (guards_equ _ _ _ (equ_toTree _))
  have next (g : Nat) {t u : CTree.{e,v} E Bn X} (c : Nat) (h : galigned t u) :
      rr_rel.{e,v} (guards g (refine_rr t c)) (guards g (refine_rr u c)) :=
    ⟨g, g, t, u, c, h, equ_refl _, equ_refl _⟩
  cases galigned_unfold.1 ha with
  | guard a b t' u' ht hu ha =>
    exact .guard (n + a) (m + b) _ _ (head (a := a + 1) hT ht) (head (a := b + 1) hU hu)
      (next 0 c ha)
  | ret a b x ht hu => exact .ret (n + a) (m + b) (.up (x, c)) (node hT ht) (node hU hu)
  | stuck a b ht hu => exact .stuck (n + a) (m + b) (node hT ht) (node hU hu)
  | step a b t' u' ht hu ha =>
    exact .step (n + a) (m + b) _ _ (node hT ht) (node hU hu) (next 1 c ha)
  | vis a b e k k' ht hu hk =>
    exact .vis (n + a) (m + b) e _ _ (node hT ht) (node hU hu) fun x => next 1 c (hk x)
  | br a b ar k k' ht hu hk =>
    rcases ar with ⟨_ | p⟩
    · exact .stuck (n + a) (m + b) (node hT ht) (node hU hu)
    · refine .guard (n + a) (m + b) _ _ ?_ ?_ (next 0 (c + 1) (hk ⟨rr_pick p c⟩))
      · rw [← guards_guard]; exact node hT ht
      · rw [← guards_guard]; exact node hU hu

theorem refine_rr_galigned (t u : CTree.{e,v} E Bn X) (c : Nat) (h : galigned t u) :
    galigned (refine_rr t c) (refine_rr u c) :=
  galigned_coind rr_rel.{e,v} rr_rel_step _ _ ⟨0, 0, t, u, c, h, equ_refl _, equ_refl _⟩

theorem galigned_map {B : Effect.{e}} {Y : Type (max e v)} (f : X → Y) {t u : CTree.{e,v} E B X}
    (ha : galigned t u) : galigned (f <$> t) (f <$> u) := by
  let R (a b : CTree.{e,v} E B Y) :=
    ∃ t u : CTree.{e,v} E B X, galigned t u ∧ a = f <$> t ∧ b = f <$> u
  have next {t u : CTree.{e,v} E B X} (h : galigned t u) : R (f <$> t) (f <$> u) :=
    ⟨_, _, h, rfl, rfl⟩
  have mapped (n : Nat) (s : CTree.{e,v} E B X) : f <$> guards n s = guards n (f <$> s) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [guards_succ, map_guard, ih]
  have head {t w : CTree.{e,v} E B X} {n} (ht : t ≅ guards n w) : (f <$> t) ≅ guards n (f <$> w) := by
    rw [← mapped]; exact map_equ f ht
  refine galigned_coind R ?_ _ _ (next ha)
  rintro _ _ ⟨t, u, ha, rfl, rfl⟩
  cases galigned_unfold.1 ha with
  | guard n m t' u' ht hu h => exact .guard n m _ _ (head ht) (head hu) (next h)
  | ret n m x ht hu => exact .ret n m _ (head ht) (head hu)
  | stuck n m ht hu => exact .stuck n m (head ht) (head hu)
  | step n m t' u' ht hu h => exact .step n m _ _ (head ht) (head hu) (next h)
  | vis n m e k k' ht hu h => exact .vis n m e _ _ (head ht) (head hu) fun x => next (h x)
  | br n m c k k' ht hu h => exact .br n m c _ _ (head ht) (head hu) fun x => next (h x)

theorem run_round_robin_galigned (t u : CTree.{e,v} E Bn X) (c : Nat) (h : galigned t u) :
    galigned ((fun p => ULift.up.{max e v + 1} p.down.1) <$> refine_rr t c)
      ((fun p => ULift.up.{max e v + 1} p.down.1) <$> refine_rr u c) :=
  galigned_map _ (refine_rr_galigned t u c h)

end RoundRobinAlign

end Tisl.Yield
