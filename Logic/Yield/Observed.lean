/- SPDX-License-Identifier: MIT -/
module

public import Logic.Yield.Policy
public import Logic.Yield.SBisimAlign
public import Logic.Utils.Utils
public import Logic.Utils.Vectors

/-!
# Scheduler with offer observations

A proof-facing mirror of the nondeterministic scheduler `schedule` that records every unfocused
scheduling point and, at each, the finite set of offered slots, before the native selection.
`forget_scheduler_offers_preserves_schedule` erases this observation tier back to `schedule` up
to strong bisimulation (← `CTree/Interp/Yield/Observed.v`).
-/

@[expose] public section
namespace Tisl.Yield
open CTree CTree.FixedPoint
universe v
open Event (Effect)

/-- A live slot of a pool of size `n`. -/
abbrev LiveSlot (n : Nat) : Type := Fin n

/-- A live slot together with the pool size it refers to. -/
structure SlotRef : Type where
  slot_pool_size : Nat
  slot_live_slot : LiveSlot slot_pool_size

def live_slot_ref {n : Nat} (i : LiveSlot n) : SlotRef := ⟨n, i⟩

/-- Observation events (Rocq `ObsSchedulingPoint n`, `ObsOffered r`). -/
inductive SchedulerObsOp : Type
  | point (n : Nat)
  | offered (r : SlotRef)

/-- Scheduler observations; every observation answers `PUnit`. -/
@[implicit_reducible] def SchedulerObs : Effect.{0} := ⟨SchedulerObsOp, fun _ => PUnit⟩
unif_hint (x : SchedulerObs.I) where |- SchedulerObs.O x ≟ PUnit

abbrev schedulerObsE : Effect.{0} := SchedulerObs

abbrev scheduler_observedE (E : Effect.{0}) : Effect.{0} := schedulerObsE ⊕ₑ (E ⊕ₑ schedE)

abbrev observed_completed (E B : Effect.{0}) := CTree.{0,1} (scheduler_observedE E) B PUnit.{2}

section ObservedSchedulerDef
variable {E B : Effect.{0}}

/-- Emit consecutive offers in the order specified by the embedding, then run the tail. -/
def offerEvents {R : Type 1} (m : Nat) : (r : Nat) → (Fin r → Fin m) →
    CTree.{0,1} (scheduler_observedE E) B R → CTree.{0,1} (scheduler_observedE E) B R
  | 0, _, tail => tail
  | r+1, embed, tail => .vis (.inl (.offered (live_slot_ref (embed 0)))) fun _ =>
      offerEvents m r (fun i => embed i.succ) tail

theorem offerEvents_bind {R S : Type 1} (m r : Nat) (embed : Fin r → Fin m)
    (tail : CTree.{0,1} (scheduler_observedE E) B R) (k : R → CTree.{0,1} (scheduler_observedE E) B S) :
    (offerEvents m r embed tail >>= k) = offerEvents m r embed (tail >>= k) := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [offerEvents, CTree.vis_bind, ih]

/-- The observed scheduler: an unfocused nonempty pool first emits a scheduling point, then offers
every slot in order (`schedule_with_offers_offer_prefix`), then selects as `schedule` does: a
singleton pool directly, larger pools by a hidden branch. Focused clauses mirror `schedule`. -/
def schedule_with_offers [Bn -< B] (n : Nat) (v : Pool E B n) (focus : Option (Fin n)) :
    observed_completed E B :=
  .iter ⟨n,v,focus,⟨⟩⟩ (scheduleTurn nd_scheduler (fun e => ⟨.inr (.inl e), id⟩) fun m pool s =>
    .vis (.inl (.point (m+1))) fun _ => offerEvents (m+1) (m+1) id
      (chooseSlot nd_scheduler (fun i => .inr (.inr i)) m s fun j s' =>
        pure (.inl ⟨m+1,pool,some j,s'⟩)))

/-- Offer the `remaining` slots `embed 0, embed 1, …`, then select. -/
def schedule_with_offers_offer_prefix [Bn -< B] (m r : Nat) (embed : LiveSlot r → LiveSlot m)
    (v : Pool E B m) : observed_completed E B :=
  offerEvents m r embed <| match (generalizing := false) m, v with
    | 0, _ => pure ⟨⟩
    | n+1, v => chooseSlot nd_scheduler (fun i => .inr (.inr i)) n ⟨⟩ fun j _ =>
        .guard (schedule_with_offers (n+1) v (some j))

end ObservedSchedulerDef

/-- Erase the observation tier: observations answer `⟨⟩`, other events are re-triggered. -/
def handle_scheduler_offers {E B : Effect.{0}} :
    (e : (scheduler_observedE E).I) → CTree.{0,0} (E ⊕ₑ schedE) B ((scheduler_observedE E).O e)
  | .inl _ => pure ⟨⟩
  | .inr e => CTree.trigger e

def forget_scheduler_offers {E B : Effect.{0}} {X : Type v} (t : CTree.{0,v} (scheduler_observedE E) B X) :
    CTree.{0,v} (E ⊕ₑ schedE) B X :=
  interpL handle_scheduler_offers t

@[simp] theorem forget_scheduler_offers_obs {E B : Effect.{0}} {X : Type v} (o : SchedulerObsOp)
    (k : PUnit → CTree.{0,v} (scheduler_observedE E) B X) :
    forget_scheduler_offers (.vis (.inl o) k) = .guard (forget_scheduler_offers (k ⟨⟩)) := rfl

@[simp] theorem forget_scheduler_offers_event {E B : Effect.{0}} {X : Type v}
    (e : (E ⊕ₑ schedE).I) (k : (E ⊕ₑ schedE).O e → CTree.{0,v} (scheduler_observedE E) B X) :
    forget_scheduler_offers (.vis (.inr e) k) =
      .vis e fun x => .guard (forget_scheduler_offers (k x)) := rfl

section ObservedScheduler
variable {E B : Effect.{0}} [Bn -< B]

/-! ## One-node facts about the observed scheduler -/

@[simp] theorem schedule_with_offers_empty_none (v : Pool E B 0) :
    (schedule_with_offers 0 v none).observe = .ret ⟨⟩ := rfl

theorem schedule_with_offers_no_focus_nonempty (n : Nat) (v : Pool E B (n + 1)) :
    (schedule_with_offers (n + 1) v none).observe =
      .vis (.inl (.point (n + 1))) fun _ =>
        schedule_with_offers_offer_prefix (n + 1) (n + 1) (fun i => i) v := by
  simp only [schedule_with_offers, observe_iter, scheduleTurn, CTree.vis_bind, observe_vis,
    offerEvents_bind]
  rw [chooseSlot_bind (F := scheduler_observedE E) nd_scheduler (fun i => .inr (.inr i)) n ⟨⟩]
  rfl

theorem schedule_with_offers_offer_prefix_succ (m n : Nat) (embed : LiveSlot (n + 1) → LiveSlot m)
    (v : Pool E B m) :
    (schedule_with_offers_offer_prefix m (n + 1) embed v).observe =
      .vis (.inl (.offered (live_slot_ref (embed 0)))) fun _ =>
        schedule_with_offers_offer_prefix m n (fun i => embed i.succ) v := rfl

theorem schedule_with_offers_offer_prefix_zero_nonempty (n : Nat)
    (embed : LiveSlot 0 → LiveSlot (n + 1)) (v : Pool E B (n + 1)) :
    (schedule_with_offers_offer_prefix (n + 1) 0 embed v).observe =
      (match n, v with
        | 0, v => .vis (.inr (.inr (0 : Nat))) fun _ => .guard (schedule_with_offers 1 v (some 0))
        | m + 1, v => CTree.brn (m + 2) fun i =>
            .vis (.inr (.inr (slot_index i))) fun _ => .guard (schedule_with_offers (m + 2) v (some i))
        : observed_completed E B).observe := by
  cases n <;> rfl

/-- The exhausted offer prefix does not depend on the (empty) embedding. -/
theorem schedule_with_offers_offer_prefix_zero (m : Nat) (embed embed' : LiveSlot 0 → LiveSlot m)
    (v : Pool E B m) :
    schedule_with_offers_offer_prefix m 0 embed v =
      schedule_with_offers_offer_prefix m 0 embed' v := by
  rw [show embed = embed' from funext fun i => i.elim0]

theorem schedule_with_offers_focused_ret (n : Nat) (v : Pool E B (n + 1)) (i : Fin (n + 1))
    (h : v[i].observe = .ret ⟨⟩) :
    (schedule_with_offers (n + 1) v (some i)).observe =
      .guard (schedule_with_offers n (v.eraseIdx i) none) := by
  simp only [schedule_with_offers, observe_iter, scheduleTurn, h]
  rfl

theorem schedule_with_offers_focused_stuck (n : Nat) (v : Pool E B (n + 1)) (i : Fin (n + 1))
    (h : v[i].observe = .stuck) : (schedule_with_offers (n + 1) v (some i)).observe = .stuck := by
  simp only [schedule_with_offers, observe_iter, scheduleTurn, h]
  rfl

theorem schedule_with_offers_focused_br (n : Nat) (v : Pool E B (n + 1)) (i : Fin (n + 1))
    {c : B.I} (k : B.O c → Thread E B) (h : v[i].observe = .br c k) :
    (schedule_with_offers (n + 1) v (some i)).observe =
      .br c fun j => .guard (schedule_with_offers (n + 1) (v.set i (k j)) (some i)) := by
  simp only [schedule_with_offers, observe_iter, scheduleTurn, h]
  rfl

theorem schedule_with_offers_focused_step (n : Nat) (v : Pool E B (n + 1)) (i : Fin (n + 1))
    (t : Thread E B) (h : v[i].observe = .step t) :
    (schedule_with_offers (n + 1) v (some i)).observe =
      .step (.guard (schedule_with_offers (n + 1) (v.set i t) (some i))) := by
  simp only [schedule_with_offers, observe_iter, scheduleTurn, h]
  rfl

theorem schedule_with_offers_focused_guard (n : Nat) (v : Pool E B (n + 1)) (i : Fin (n + 1))
    (t : Thread E B) (h : v[i].observe = .guard t) :
    (schedule_with_offers (n + 1) v (some i)).observe =
      .guard (schedule_with_offers (n + 1) (v.set i t) (some i)) := by
  simp only [schedule_with_offers, observe_iter, scheduleTurn, h]
  rfl

theorem schedule_with_offers_focused_yield (n : Nat) (v : Pool E B (n + 1)) (i : Fin (n + 1))
    (k : PUnit → Thread E B) (h : v[i].observe = .vis (.inl ⟨⟩) k) :
    (schedule_with_offers (n + 1) v (some i)).observe =
      .guard (schedule_with_offers (n + 1) (v.set i (k ⟨⟩)) none) := by
  simp only [schedule_with_offers, observe_iter, scheduleTurn, h]
  rfl

theorem schedule_with_offers_focused_fork (n : Nat) (v : Pool E B (n + 1)) (i : Fin (n + 1))
    (k : Bool → Thread E B) (h : v[i].observe = .vis (.inr (.inl ⟨⟩)) k) :
    (schedule_with_offers (n + 1) v (some i)).observe =
      .guard (schedule_with_offers (n + 2) (Vector.cons (k true) (v.set i (k false)))
        (some i.succ)) := by
  simp only [schedule_with_offers, observe_iter, scheduleTurn, h]
  rfl

theorem schedule_with_offers_focused_user_event (n : Nat) (v : Pool E B (n + 1))
    (i : Fin (n + 1)) (e : E.I) (k : E.O e → Thread E B)
    (h : v[i].observe = .vis (.inr (.inr e)) k) :
    (schedule_with_offers (n + 1) v (some i)).observe =
      .vis (.inr (.inl e)) fun x => .guard (schedule_with_offers (n + 1) (v.set i (k x)) (some i)) := by
  simp only [schedule_with_offers, observe_iter, scheduleTurn, h]
  rfl

/-! Tree-level forms of the unfocused one-node facts. -/

theorem swo_empty_equ (v : Pool E B 0) : schedule_with_offers 0 v none ≅ .ret ⟨⟩ :=
  equ_of_observe_eq (schedule_with_offers_empty_none v)

theorem swo_no_focus_equ (n : Nat) (v : Pool E B (n + 1)) :
    schedule_with_offers (n + 1) v none ≅
      .vis (.inl (.point (n + 1))) fun _ =>
        schedule_with_offers_offer_prefix (n + 1) (n + 1) (fun i => i) v :=
  equ_of_observe_eq (schedule_with_offers_no_focus_nonempty n v)

theorem swo_prefix_succ_equ (m n : Nat) (embed : LiveSlot (n + 1) → LiveSlot m) (v : Pool E B m) :
    schedule_with_offers_offer_prefix m (n + 1) embed v =
      .vis (.inl (.offered (live_slot_ref (embed 0)))) fun _ =>
        schedule_with_offers_offer_prefix m n (fun i => embed i.succ) v :=
  rfl

theorem swo_prefix_zero_nonempty_equ (n : Nat) (embed : LiveSlot 0 → LiveSlot (n + 1))
    (v : Pool E B (n + 1)) :
    schedule_with_offers_offer_prefix (n + 1) 0 embed v =
      (match n, v with
        | 0, v => .vis (.inr (.inr (0 : Nat))) fun _ => .guard (schedule_with_offers 1 v (some 0))
        | m + 1, v => CTree.brn (m + 2) fun i =>
            .vis (.inr (.inr (slot_index i))) fun _ => .guard (schedule_with_offers (m + 2) v (some i))
        : observed_completed E B) := by
  cases n <;> rfl

/-! ## Pool congruence -/

/-- Equal pools in the root, offer, choice and selected phases (Rocq `observed_pool_rel`). -/
inductive ObservedPoolRel : observed_completed E B → observed_completed E B → Prop
  | root (n : Nat) (v w : Pool E B n) (focus : Option (Fin n)) :
      pool_equ v w →
      ObservedPoolRel (schedule_with_offers n v focus) (schedule_with_offers n w focus)
  | offer (m r : Nat) (embed : LiveSlot r → LiveSlot m) (v w : Pool E B m) :
      pool_equ v w →
      ObservedPoolRel (schedule_with_offers_offer_prefix m r embed v)
        (schedule_with_offers_offer_prefix m r embed w)
  | choice (n : Nat) (v w : Pool E B (n + 2)) :
      pool_equ v w →
      ObservedPoolRel
        (CTree.brn (n + 2) fun i =>
          .vis (.inr (.inr (slot_index i))) fun _ => .guard (schedule_with_offers (n + 2) v (some i)))
        (CTree.brn (n + 2) fun i =>
          .vis (.inr (.inr (slot_index i))) fun _ => .guard (schedule_with_offers (n + 2) w (some i)))
  | selected (n : Nat) (v w : Pool E B (n + 1)) (i : Fin (n + 1)) :
      pool_equ v w →
      ObservedPoolRel
        (.vis (.inr (.inr (slot_index i))) fun _ => .guard (schedule_with_offers (n + 1) v (some i)))
        (.vis (.inr (.inr (slot_index i))) fun _ => .guard (schedule_with_offers (n + 1) w (some i)))

theorem schedule_with_offers_pool_proper (n : Nat) (v w : Pool E B n) (focus : Option (Fin n))
    (hvw : pool_equ v w) : schedule_with_offers n v focus = schedule_with_offers n w focus := by
  rw [Vector.ext fun i h => hvw ⟨i, h⟩]

theorem schedule_with_offers_focus_guards (a n : Nat) (v : Pool E B (n+1)) (i : Fin (n+1))
    (x : Thread E B) (hx : GuardPath a v[i] x) :
    GuardPath a (schedule_with_offers (n+1) v (some i))
      (schedule_with_offers (n+1) (v.set i x) (some i)) := by
  have path {b t u} (p : GuardPath b t u) :
      GuardPath b (schedule_with_offers (n+1) (v.set i t) (some i))
        (schedule_with_offers (n+1) (v.set i u) (some i)) := by
    induction p with
    | nil => exact .nil _
    | @cons t q z b ho _ ih =>
      refine .cons ?_ ih
      have h := schedule_with_offers_focused_guard n (v.set i t) i q (by simpa using ho)
      rw [Vector.set_set (xs := v) t i.isLt] at h
      exact h
  exact (schedule_with_offers_pool_proper _ _ _ (some i) (pool_replace_current v i)) ▸ path hx

/-! ## Erasure of the observation tier, node by node -/

theorem forget_scheduler_offers_no_focus_nonempty_unfold (n : Nat) (v : Pool E B (n + 1)) :
    forget_scheduler_offers (schedule_with_offers (n + 1) v none) ≅
      .guard (forget_scheduler_offers
        (schedule_with_offers_offer_prefix (n + 1) (n + 1) (fun i => i) v)) :=
  interpL_equ handle_scheduler_offers (swo_no_focus_equ n v)

theorem forget_scheduler_offers_offer_prefix_succ_stutter (m n : Nat)
    (embed : LiveSlot (n + 1) → LiveSlot m) (v : Pool E B m) :
    forget_scheduler_offers (schedule_with_offers_offer_prefix m (n + 1) embed v) ~
      forget_scheduler_offers
        (schedule_with_offers_offer_prefix m n (fun i => embed i.succ) v) := by
  rw [swo_prefix_succ_equ, forget_scheduler_offers_obs]
  exact sb_guard _

theorem forget_scheduler_offers_offer_prefix_stutter (m r : Nat) (embed : LiveSlot r → LiveSlot m)
    (v : Pool E B m) :
    forget_scheduler_offers (schedule_with_offers_offer_prefix m r embed v) ~
      forget_scheduler_offers (schedule_with_offers_offer_prefix m 0 (fun i => i.elim0) v) := by
  induction r with
  | zero => rw [schedule_with_offers_offer_prefix_zero m embed]; exact sbisim_refl _
  | succ r ih =>
    exact sbisim_trans (forget_scheduler_offers_offer_prefix_succ_stutter m r embed v) (ih _)

theorem forget_scheduler_offers_no_focus_stutters_to_offer_prefix (n : Nat)
    (v : Pool E B (n + 1)) :
    forget_scheduler_offers (schedule_with_offers (n + 1) v none) ~
      forget_scheduler_offers
        (schedule_with_offers_offer_prefix (n + 1) (n + 1) (fun i => i) v) := by
  exact sbisim_trans (equ_sbisim (forget_scheduler_offers_no_focus_nonempty_unfold n v)) (sb_guard _)

/-- Needs `LawfulSubeffect Bn B` (unlike Rocq) to pick the only branch of a unary `brn`. -/
theorem forget_scheduler_offers_offer_prefix_zero_nonempty_unfold [LawfulSubeffect Bn B]
    (n : Nat) (embed : LiveSlot 0 → LiveSlot (n + 1)) (v : Pool E B (n + 1)) :
    forget_scheduler_offers (schedule_with_offers_offer_prefix (n + 1) 0 embed v) ~
      CTree.brn (n + 1) fun i =>
        .vis (.inr (slot_index i)) fun _ =>
          forget_scheduler_offers (schedule_with_offers (n + 1) v (some i)) := by
  rw [swo_prefix_zero_nonempty_equ]
  cases n with
  | zero =>
    obtain ⟨y, -⟩ := LawfulSubeffect.map_surj (E₁ := Bn) (E₂ := B) (⟨1⟩ : ULift Nat)
      (⟨0⟩ : ULift (Fin 1))
    refine sbisim_symm (sb_br_l _ y _ _ fun x => ?_)
    show CTree.vis _ _ ~ _
    rw [fin1_eq (ULift.down _), forget_scheduler_offers_event]
    exact sbisim_vis_id _ _ _ fun _ => ⟨sbisim_symm (sb_guard_l (sb_guard _)), rfl⟩
  | succ n =>
    simp only [forget_scheduler_offers, CTree.brn, CTree.br', interpL_br']
    refine sb_br_id _ _ _ fun x => sb_guard_l ?_
    exact sbisim_vis_id _ _ _ fun _ => ⟨sb_guard_l (sb_guard _), rfl⟩

theorem forget_scheduler_offers_no_focus_projection_to_focused [LawfulSubeffect Bn B] (n : Nat)
    (v : Pool E B (n + 1)) :
    forget_scheduler_offers (schedule_with_offers (n + 1) v none) ~
      CTree.brn (n + 1) fun i =>
        .vis (.inr (slot_index i)) fun _ =>
          forget_scheduler_offers (schedule_with_offers (n + 1) v (some i)) :=
  sbisim_trans (forget_scheduler_offers_no_focus_stutters_to_offer_prefix n v)
    (sbisim_trans (forget_scheduler_offers_offer_prefix_stutter _ _ _ v)
      (forget_scheduler_offers_offer_prefix_zero_nonempty_unfold n _ v))

theorem forget_scheduler_offers_empty_no_focus_projection (v : Pool E B 0) :
    forget_scheduler_offers (schedule_with_offers 0 v none) ~ (pure ⟨⟩ : Completed E B) := by
  exact equ_sbisim (interpL_equ handle_scheduler_offers (swo_empty_equ v))

/-! ## The erased observed scheduler, node by node -/

/-- The observed scheduler with its observation tier erased. -/
def erased_schedule (n : Nat) (v : Pool E B n) (focus : Option (Fin n)) : Completed E B :=
  forget_scheduler_offers (schedule_with_offers n v focus)

theorem erased_focused_ret_equ (n : Nat) (v : Pool E B (n + 1)) (i : Fin (n + 1))
    (h : v[i].observe = .ret ⟨⟩) :
    erased_schedule (n + 1) v (some i) ≅ .guard (erased_schedule n (v.eraseIdx i) none) := by
  apply equ_of_observe_eq
  rw [erased_schedule, forget_scheduler_offers, observe_interpL, schedule_with_offers_focused_ret n v i h]
  rfl

theorem erased_focused_stuck_equ (n : Nat) (v : Pool E B (n + 1)) (i : Fin (n + 1))
    (h : v[i].observe = .stuck) : erased_schedule (n + 1) v (some i) ≅ .stuck := by
  apply equ_of_observe_eq
  rw [erased_schedule, forget_scheduler_offers, observe_interpL, schedule_with_offers_focused_stuck n v i h]
  rfl

theorem erased_focused_br_equ (n : Nat) (v : Pool E B (n + 1)) (i : Fin (n + 1)) {c : B.I}
    (k : B.O c → Thread E B) (h : v[i].observe = .br c k) :
    erased_schedule (n + 1) v (some i) ≅
      .br c fun j => guards 2 (erased_schedule (n + 1) (v.set i (k j)) (some i)) := by
  apply equ_of_observe_eq
  rw [erased_schedule, forget_scheduler_offers, observe_interpL, schedule_with_offers_focused_br n v i k h]
  rfl

theorem erased_focused_step_equ (n : Nat) (v : Pool E B (n + 1)) (i : Fin (n + 1))
    (t : Thread E B) (h : v[i].observe = .step t) :
    erased_schedule (n + 1) v (some i) ≅
      .step (guards 2 (erased_schedule (n + 1) (v.set i t) (some i))) := by
  apply equ_of_observe_eq
  rw [erased_schedule, forget_scheduler_offers, observe_interpL, schedule_with_offers_focused_step n v i t h]
  rfl

theorem erased_focused_guard_equ (n : Nat) (v : Pool E B (n + 1)) (i : Fin (n + 1))
    (t : Thread E B) (h : v[i].observe = .guard t) :
    erased_schedule (n + 1) v (some i) ≅ .guard (erased_schedule (n + 1) (v.set i t) (some i)) := by
  apply equ_of_observe_eq
  rw [erased_schedule, forget_scheduler_offers, observe_interpL, schedule_with_offers_focused_guard n v i t h]
  rfl

theorem erased_focused_yield_equ (n : Nat) (v : Pool E B (n + 1)) (i : Fin (n + 1))
    (k : PUnit → Thread E B) (h : v[i].observe = .vis (.inl ⟨⟩) k) :
    erased_schedule (n + 1) v (some i) ≅
      .guard (erased_schedule (n + 1) (v.set i (k ⟨⟩)) none) := by
  apply equ_of_observe_eq
  rw [erased_schedule, forget_scheduler_offers, observe_interpL, schedule_with_offers_focused_yield n v i k h]
  rfl

theorem erased_focused_fork_equ (n : Nat) (v : Pool E B (n + 1)) (i : Fin (n + 1))
    (k : Bool → Thread E B) (h : v[i].observe = .vis (.inr (.inl ⟨⟩)) k) :
    erased_schedule (n + 1) v (some i) ≅
      .guard (erased_schedule (n + 2) (Vector.cons (k true) (v.set i (k false)))
        (some i.succ)) := by
  apply equ_of_observe_eq
  rw [erased_schedule, forget_scheduler_offers, observe_interpL, schedule_with_offers_focused_fork n v i k h]
  rfl

theorem erased_focused_user_event_equ (n : Nat) (v : Pool E B (n + 1)) (i : Fin (n + 1))
    (e : E.I) (k : E.O e → Thread E B) (h : v[i].observe = .vis (.inr (.inr e)) k) :
    erased_schedule (n + 1) v (some i) ≅
      .vis (.inl e) fun x => guards 2 (erased_schedule (n + 1) (v.set i (k x)) (some i)) := by
  apply equ_of_observe_eq
  rw [erased_schedule, forget_scheduler_offers, observe_interpL, schedule_with_offers_focused_user_event n v i e k h]
  rfl

theorem forget_scheduler_offers_focused_br_projection (n : Nat) (v : Pool E B (n + 1))
    (i : Fin (n + 1)) {c : B.I} (k : B.O c → Thread E B) (h : v[i].observe = .br c k) :
    forget_scheduler_offers (schedule_with_offers (n + 1) v (some i)) ~
      .br c fun j =>
        forget_scheduler_offers (schedule_with_offers (n + 1) (v.set i (k j)) (some i)) := by
  refine sbisim_trans (equ_sbisim (erased_focused_br_equ n v i k h)) ?_
  exact sb_br_id _ _ _ fun _ => sb_guard_l (sb_guard _)

theorem forget_scheduler_offers_focused_step_projection (n : Nat) (v : Pool E B (n + 1))
    (i : Fin (n + 1)) (t : Thread E B) (h : v[i].observe = .step t) :
    forget_scheduler_offers (schedule_with_offers (n + 1) v (some i)) ~
      .step (forget_scheduler_offers (schedule_with_offers (n + 1) (v.set i t) (some i))) := by
  refine sbisim_trans (equ_sbisim (erased_focused_step_equ n v i t h)) ?_
  exact sb_step (sb_guard_l (sb_guard _))

theorem forget_scheduler_offers_focused_fork_projection (n : Nat) (v : Pool E B (n + 1))
    (i : Fin (n + 1)) (k : Bool → Thread E B) (h : v[i].observe = .vis (.inr (.inl ⟨⟩)) k) :
    forget_scheduler_offers (schedule_with_offers (n + 1) v (some i)) ~
      .guard (forget_scheduler_offers (schedule_with_offers (n + 2)
        (Vector.cons (k true) (v.set i (k false))) (some i.succ))) := by
  exact equ_sbisim (erased_focused_fork_equ n v i k h)

theorem forget_scheduler_offers_focused_user_event_projection (n : Nat) (v : Pool E B (n + 1))
    (i : Fin (n + 1)) (e : E.I) (k : E.O e → Thread E B)
    (h : v[i].observe = .vis (.inr (.inr e)) k) :
    forget_scheduler_offers (schedule_with_offers (n + 1) v (some i)) ~
      .vis (.inl e) fun x =>
        forget_scheduler_offers (schedule_with_offers (n + 1) (v.set i (k x)) (some i)) := by
  refine sbisim_trans (equ_sbisim (erased_focused_user_event_equ n v i e k h)) ?_
  exact sbisim_vis_id _ _ _ fun _ => ⟨sb_guard_l (sb_guard _), rfl⟩

omit [Bn -< B] in
theorem forget_scheduler_offers_guards (a : Nat) (t : observed_completed E B) :
    forget_scheduler_offers (guards a t) = guards a (forget_scheduler_offers t) := by
  induction a with
  | zero => rfl
  | succ a ih => rw [guards_succ, guards_succ, ← ih]; exact interpL_guard _ _

theorem erased_focus_guards (a n : Nat) (v : Pool E B (n + 1)) (i : Fin (n + 1)) (x : Thread E B)
    (hx : GuardPath a v[i] x) :
    erased_schedule (n + 1) v (some i) ≅
      guards a (erased_schedule (n + 1) (v.set i x) (some i)) := by
  unfold erased_schedule
  rw [← forget_scheduler_offers_guards]
  exact interpL_equ _ (schedule_with_offers_focus_guards a n v i x hx).equ_guards

theorem erased_offer_prefix_guards : ∀ (m r : Nat) (embed : LiveSlot r → LiveSlot m)
    (v : Pool E B m),
    forget_scheduler_offers (schedule_with_offers_offer_prefix m r embed v) =
      guards r (forget_scheduler_offers
        (schedule_with_offers_offer_prefix m 0 (fun i => i.elim0) v)) := by
  intro m r
  induction r with
  | zero => intro embed v; rw [schedule_with_offers_offer_prefix_zero m embed]; rfl
  | succ r ih =>
    intro embed v
    rw [swo_prefix_succ_equ, forget_scheduler_offers_obs, ih, guards_succ]

/-- The erased post-offer selection: a singleton pool selects directly, a larger one branches. -/
def erased_pick : (n : Nat) → Pool E B (n + 1) → Completed E B
  | 0, v => .vis (.inr (0 : Nat)) fun _ => guards 2 (erased_schedule 1 v (some 0))
  | n + 1, v => CTree.brn (n + 2) fun i =>
      .guard (.vis (.inr (slot_index i)) fun _ => guards 2 (erased_schedule (n + 2) v (some i)))

theorem erased_prefix_zero_equ (n : Nat) (embed : LiveSlot 0 → LiveSlot (n + 1))
    (v : Pool E B (n + 1)) :
    forget_scheduler_offers (schedule_with_offers_offer_prefix (n + 1) 0 embed v) =
      erased_pick n v := by
  rw [swo_prefix_zero_nonempty_equ]
  cases n <;> rfl

theorem erased_no_focus_guards (n : Nat) (v : Pool E B (n + 1)) :
    erased_schedule (n + 1) v none ≅ guards (n + 2) (erased_pick n v) := by
  have h := forget_scheduler_offers_no_focus_nonempty_unfold n v
  rw [erased_offer_prefix_guards, erased_prefix_zero_equ] at h
  exact h

/-! ## The erased observed scheduler is guard-aligned with `schedule` -/

/-- Proof relation for the alignment (Rocq `erased_offers_rel`): guard-equivalent pools at a
scheduler root, inside the offer prefix, at the hidden selection, or after the selection event,
each behind finitely many guards. Both focused slots are normalized together. -/
inductive ErasedOffersRel : Completed E B → Completed E B → Prop
  | node (a b n : Nat) (ts us : Pool E B n) (focus : Option (Fin n)) {T U : Completed E B} :
      pool_guard_equ ts us → T ≅ guards a (erased_schedule n ts focus) →
      U ≅ guards b (schedule n us focus) → ErasedOffersRel T U
  | offer (a b n r : Nat) (embed : LiveSlot r → LiveSlot (n + 1)) (ts us : Pool E B (n + 1))
      {T U : Completed E B} : pool_guard_equ ts us →
      T ≅ guards a (forget_scheduler_offers
        (schedule_with_offers_offer_prefix (n + 1) r embed ts)) →
      U ≅ guards b (schedule (n + 1) us none) → ErasedOffersRel T U
  | choice (a b n : Nat) (ts us : Pool E B (n + 2)) {T U : Completed E B} :
      pool_guard_equ ts us → T ≅ guards a (erased_pick (n + 1) ts) →
      U ≅ (guards b (CTree.brn (n + 2) fun i =>
        .vis (.inr (slot_index i)) fun _ => .guard (schedule (n + 2) us (some i))) : Completed E B) →
      ErasedOffersRel T U
  | selected (a b n : Nat) (ts us : Pool E B (n + 1)) (i : Fin (n + 1)) {T U : Completed E B} :
      pool_guard_equ ts us →
      T ≅ (guards a (.vis (.inr (slot_index i)) fun _ =>
        guards 2 (erased_schedule (n + 1) ts (some i))) : Completed E B) →
      U ≅ (guards b (.vis (.inr (slot_index i)) fun _ =>
        .guard (schedule (n + 1) us (some i))) : Completed E B) →
      ErasedOffersRel T U

omit [Bn -< B] in
private theorem eraseUnderGuards {t u z : Completed E B} {n} (ht : t ≅ guards n u) (hu : u ≅ z) :
    t ≅ guards n z := equ_trans ht (guards_equ n _ _ hu)

theorem erased_pick_step (a b n : Nat) (ts us : Pool E B (n + 1)) {T U : Completed E B}
    (hp : pool_guard_equ ts us) (hT : T ≅ guards a (erased_pick n ts))
    (hU : U ≅ guards b (schedule (n + 1) us none)) : GalignF ErasedOffersRel T U := by
  have head := eraseUnderGuards hU (schedule_no_focus_nonempty n us)
  cases n with
  | zero => exact .vis a b _ _ _ hT head fun _ => .node 2 1 1 ts us (some 0) hp (equ_refl _) (equ_refl _)
  | succ n => exact .br a b _ _ _ hT head fun _ => .selected 1 0 (n+1) ts us _ hp (equ_refl _) (equ_refl _)

private theorem erased_focus_step (n m N : Nat) (ts us : Pool E B (N+1)) (i : Fin (N+1))
    {T U : Completed E B} (hp : pool_guard_equ ts us)
    (ho : ts[i].observe = us[i].observe)
    (hT : T ≅ guards n (erased_schedule (N+1) ts (some i)))
    (hU : U ≅ guards m (schedule (N+1) us (some i))) :
    GalignF ErasedOffersRel T U := by
  have guarded {t q z : Completed E B} {a} (ht : t ≅ guards a q) (he : q ≅ .guard z) :
      t ≅ guards (a+1) z := by rw [← guards_guard]; exact eraseUnderGuards ht he
  generalize hs : ts[i].observe = o
  have hu := ho.symm.trans hs
  cases o with
  | ret r =>
    exact .guard n m _ _ (guarded hT (erased_focused_ret_equ N ts i hs))
      (guarded hU (schedule_policy_focused_ret_equ nd_scheduler N us i ⟨⟩ hu))
      (.node 0 0 N _ _ none (pool_guard_equ_remove ts us i hp) (equ_refl _) (equ_refl _))
  | stuck =>
    exact .stuck n m (eraseUnderGuards hT (erased_focused_stuck_equ N ts i hs))
      (eraseUnderGuards hU (schedule_policy_focused_stuck_equ nd_scheduler N us i ⟨⟩ hu))
  | guard t =>
    exact .guard n m _ _ (guarded hT (erased_focused_guard_equ N ts i t hs))
      (guarded hU (schedule_policy_focused_guard_equ nd_scheduler N us i t ⟨⟩ hu))
      (.node 0 0 _ _ _ _ (pool_guard_equ_replace ts us i t hp) (equ_refl _) (equ_refl _))
  | step t =>
    exact .step n m _ _ (eraseUnderGuards hT (erased_focused_step_equ N ts i t hs))
      (eraseUnderGuards hU (schedule_policy_focused_step_equ nd_scheduler N us i t ⟨⟩ hu))
      (.node 2 1 _ _ _ _ (pool_guard_equ_replace ts us i t hp) (equ_refl _) (equ_refl _))
  | br c k =>
    exact .br n m c _ _ (eraseUnderGuards hT (erased_focused_br_equ N ts i k hs))
      (eraseUnderGuards hU (schedule_policy_focused_br_equ nd_scheduler N us i k ⟨⟩ hu))
      fun x => .node 2 1 _ _ _ _ (pool_guard_equ_replace ts us i (k x) hp)
        (equ_refl _) (equ_refl _)
  | vis e k =>
    rcases e with ⟨⟩ | ⟨⟩ | e
    · exact .guard n m _ _ (guarded hT (erased_focused_yield_equ N ts i k hs))
        (guarded hU (schedule_policy_focused_yield_equ nd_scheduler N us i k ⟨⟩ hu))
        (.node 0 0 _ _ _ none (pool_guard_equ_replace ts us i _ hp) (equ_refl _) (equ_refl _))
    · exact .guard n m _ _ (guarded hT (erased_focused_fork_equ N ts i k hs))
        (guarded hU (schedule_policy_focused_fork_equ nd_scheduler N us i k ⟨⟩ hu))
        (.node 0 0 _ _ _ (some i.succ)
          (pool_guard_equ_cons _ _ _ (pool_guard_equ_replace ts us i _ hp)) (equ_refl _) (equ_refl _))
    · exact .vis n m (.inl e) _ _
        (eraseUnderGuards hT (erased_focused_user_event_equ N ts i e k hs))
        (eraseUnderGuards hU (schedule_policy_focused_user_event_equ nd_scheduler N us i e k ⟨⟩ hu))
        fun x => .node 2 1 _ _ _ _ (pool_guard_equ_replace ts us i (k x) hp)
          (equ_refl _) (equ_refl _)

theorem erased_offers_rel_step (T U : Completed E B) (hr : ErasedOffersRel T U) :
    GalignF ErasedOffersRel T U := by
  match hr with
  | .offer a b n r embed ts us hp hT hU =>
    rw [erased_offer_prefix_guards, erased_prefix_zero_equ, ← guards_add] at hT
    exact erased_pick_step (a+r) b n ts us hp hT hU
  | .choice a b n ts us hp hT hU =>
    exact .br a b _ _ _ hT hU fun _ => .selected 1 0 (n+1) ts us _ hp (equ_refl _) (equ_refl _)
  | .selected a b n ts us i hp hT hU =>
    exact .vis a b _ _ _ hT hU fun _ => .node 2 1 (n+1) ts us (some i) hp (equ_refl _) (equ_refl _)
  | .node a b 0 ts us none hp hT hU =>
    exact .ret a b ⟨⟩ (eraseUnderGuards hT (interpL_equ _ (swo_empty_equ ts)))
      (eraseUnderGuards hU (schedule_policy_empty_equ nd_scheduler us ⟨⟩))
  | .node a b (n+1) ts us none hp hT hU =>
    apply erased_pick_step (a+(n+2)) b n ts us hp _ hU
    rw [guards_add]
    exact eraseUnderGuards hT (erased_no_focus_guards n ts)
  | .node a b 0 ts us (some i) hp hT hU => exact i.elim0
  | .node a b (n+1) ts us (some i) hp hT hU =>
    obtain ⟨p, q, x, y, px, py, hxy⟩ := guard_equ_guards _ _ (hp i)
    apply erased_focus_step (a+p) (b+q) n (ts.set i x) (us.set i y) i
    · exact vector_replace_pointwise (fun p q : Thread E B => guard_equ p q)
        ts us i x y (fun j _ => hp j) (.rel (.inl hxy))
    · simpa using hxy
    · rw [guards_add]; exact eraseUnderGuards hT (erased_focus_guards p n ts i x px)
    · rw [guards_add]; exact eraseUnderGuards hU (schedule_focus_guards q n us i y py)

theorem forget_scheduler_offers_schedule_galigned (n : Nat) (ts us : Pool E B n)
    (focus : Option (Fin n)) (hp : pool_guard_equ ts us) :
    galigned (forget_scheduler_offers (schedule_with_offers n ts focus)) (schedule n us focus) :=
  galigned_coind ErasedOffersRel erased_offers_rel_step _ _ (.node 0 0 n ts us focus hp (equ_refl _) (equ_refl _))

theorem forget_scheduler_offers_offer_prefix_galigned (n r : Nat)
    (embed : LiveSlot r → LiveSlot (n + 1)) (ts us : Pool E B (n + 1)) (hp : pool_guard_equ ts us) :
    galigned (forget_scheduler_offers (schedule_with_offers_offer_prefix (n + 1) r embed ts))
      (schedule (n + 1) us none) :=
  galigned_coind ErasedOffersRel erased_offers_rel_step _ _
    (.offer 0 0 n r embed ts us hp (equ_refl _) (equ_refl _))

/-- Erasing the observation tier gives back the native nondeterministic scheduler. -/
theorem forget_scheduler_offers_preserves_schedule (n : Nat) (v : Pool E B n)
    (focus : Option (Fin n)) :
    forget_scheduler_offers (schedule_with_offers n v focus) ~ schedule n v focus :=
  galigned_sbisim _ _ (forget_scheduler_offers_schedule_galigned n v v focus fun _ => .refl _)

end ObservedScheduler

/-! ## Every live slot is offered at a no-focus scheduling point -/

section OfferedPrefix
variable {E B : Effect.{0}}

/-- `i` is offered within the finite prefix of scheduler observations of a tree (Rocq
`offered_in_scheduler_prefix`). -/
inductive OfferedInSchedulerPrefix (n : Nat) (i : LiveSlot n) : observed_completed E B → Prop
  | here {t : observed_completed E B} (k : PUnit → observed_completed E B) :
      t.observe = .vis (.inl (.offered (live_slot_ref i))) k → OfferedInSchedulerPrefix n i t
  | later {t : observed_completed E B} (obs : SchedulerObsOp) (k : PUnit → observed_completed E B) :
      t.observe = .vis (.inl obs) k → OfferedInSchedulerPrefix n i (k ⟨⟩) →
      OfferedInSchedulerPrefix n i t

theorem schedule_with_offers_offer_prefix_offers [Bn -< B] (m : Nat) : ∀ (n : Nat)
    (embed : LiveSlot n → LiveSlot m) (v : Pool E B m) (i : LiveSlot n),
    OfferedInSchedulerPrefix m (embed i) (schedule_with_offers_offer_prefix m n embed v) := by
  intro n
  induction n with
  | zero => intro _ _ i; exact i.elim0
  | succ n ih =>
    intro embed v i
    cases i using Fin.cases with
    | zero => exact .here _ (schedule_with_offers_offer_prefix_succ m n embed v)
    | succ j =>
      exact .later _ _ (schedule_with_offers_offer_prefix_succ m n embed v)
        (ih (fun j => embed j.succ) v j)

theorem show_no_focus_offers_every_live_slot_prefix [Bn -< B] (n : Nat) (v : Pool E B (n + 1))
    (i : LiveSlot (n + 1)) :
    OfferedInSchedulerPrefix (n + 1) i (schedule_with_offers (n + 1) v none) :=
  .later _ _ (schedule_with_offers_no_focus_nonempty n v)
    (schedule_with_offers_offer_prefix_offers (n + 1) (n + 1) (fun i => i) v i)

end OfferedPrefix

end Tisl.Yield
