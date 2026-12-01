/- SPDX-License-Identifier: MIT -/
module

public import Logic.Yield.Mod
public import Logic.Interp.Refine
public import Logic.Interp.State
public import Logic.CTree.Trace
public import Logic.Events.Writer

/-!
# The policy-scheduled, instrumented runner

`schedule_policy sch` leaves a `Scheduled i` event at every scheduling decision; here the decision
is logged as `.inr i` next to the program's own observations (`.inl _`), so the interpreted runner
has observation type `W ⊕ Nat`. Also: `translate` helpers and the exact node equations of the
runner (← `CTree/Interp/Yield/Policy.v`).
-/

@[expose] public section
namespace Tisl.Yield
open CTree CTree.FixedPoint
open Event (Effect)

/-! ## Handlers and the instrumented runner -/

/-- Relabel a program log as a left observation (Rocq `relabel_log : writerE W ~> writerE (W+nat)`,
as a `translate` event morphism). -/
def relabel_log {W : Type} :
    (e : (writerE W).I) →
      (f : (writerE (W ⊕ Nat)).I) × ((writerE (W ⊕ Nat)).O f → (writerE W).O e) :=
  fun w => ⟨.inl w, fun _ => ⟨⟩⟩

/-- Log a scheduling decision as a right observation. -/
def sched_handler {W Sg : Type} :
    (e : schedE.I) → StateT Sg (ctreeW.{0,0} (W ⊕ Nat) Bn) (schedE.O e) :=
  fun i σ => .vis (E := writerE (W ⊕ Nat)) (.inr i) fun _ => pure (⟨⟩, σ)

/-- User events through `h` (relabelled), scheduling decisions through `sched_handler`. -/
def policy_handler {E : Effect.{0}} {W Sg : Type}
    (h : (e : E.I) → StateT Sg (ctreeW.{0,0} W Bn) (E.O e)) :
    (e : (E ⊕ₑ schedE).I) → StateT Sg (ctreeW.{0,0} (W ⊕ Nat) Bn) ((E ⊕ₑ schedE).O e)
  | .inl e => fun σ => translate relabel_log (h e σ)
  | .inr e => sched_handler e

/-- The policy-scheduled runner, instrumented by `policy_handler h`. -/
def interp_schedule_fair {E : Effect.{0}} {W Sg : Type} (sch : Scheduler)
    (h : (e : E.I) → StateT Sg (ctreeW.{0,0} W Bn) (E.O e)) (n : Nat) (ts : Pool E Bn n)
    (focus : Option (Fin n)) (st : sch.sched_state) (σ : Sg) :
    ctreeW.{0,1} (W ⊕ Nat) Bn (PUnit.{2} × Sg) :=
  interp_stateL (policy_handler h) (schedule_policy sch n ts focus st) σ

/-- Program observations only: scheduling logs never satisfy `fair_obs P`. -/
def fair_obs {W : Type} (P : W → Prop) : W ⊕ Nat → Prop
  | .inl w => P w
  | .inr _ => False

/-! ## `translate` helpers -/

section TranslateHelpers
variable {E F B : Effect.{u}} {X Y : Type (max u v)} (f : (e : E.I) → (e' : F.I) × (F.O e' → E.O e))

theorem translate_stuck_node : translate f (.stuck : CTree.{u,v} E B X) = .stuck := translate_stuck f

@[grind =] theorem translate_mapConst (x : X) (t : CTree.{u,v} E B Y) :
    translate f (Functor.mapConst x t) = Functor.mapConst x (translate f t) :=
  translate_map f (fun _ => x) t

end TranslateHelpers

theorem translate_emit_list {W : Type} {X : Type v} (os : List W) (t : ctreeW.{0,v} W Bn X) :
    translate relabel_log (emit_list os t) = emit_list (os.map .inl) (translate relabel_log t) := by
  induction os with
  | nil => rfl
  | cons o os ih => simp only [emit_list_cons, translate_vis, List.map_cons]; rw [← ih]; rfl

theorem translate_log_bind {W : Type} {X : Type v} (o : W) (t : ctreeW.{0,v} W Bn X) :
    translate relabel_log (log o >>= fun _ => t) =
      (log (.inl o) >>= fun _ => translate relabel_log t) := by
  simp only [log, vis_bind, pure_bind, translate_vis]; rfl

@[grind =] theorem translate_log {W : Type} (o : W) :
    translate relabel_log (log o : ctreeW.{0,v} W Bn PUnit.{v+1}) = log (.inl o) := by
  simp only [log, translate_vis, translate_ret]; rfl

/-- A relabelled trigger interpretation is the relabelled handler response up to the trigger's
administrative guard. -/
theorem translate_interp_state_trigger_bind {E : Effect.{0}} {W Sg : Type} {X : Type v}
    (h : (e : E.I) → StateT Sg (ctreeW.{0,0} W Bn) (E.O e)) (e : E.I)
    (k : E.O e × Sg → ctreeW.{0,v} (W ⊕ Nat) Bn X) (σ : Sg) :
    (CTree.lift (translate relabel_log (interp_state h (CTree.trigger e : CTree E Bn (E.O e)) σ))
        >>= fun p => k p.down) ~
      (CTree.lift (translate relabel_log (h e σ)) >>= fun p => k p.down) := by
  rw [interp_state_trigger, translate_bind, lift_bind, bind_assoc]
  exact sbisim_bind_eq _ fun x => sb_guard (k x.down)

/-! ## Structural equations of the instrumented runner -/

section FairInterpretation
variable {E : Effect.{0}} {W Sg : Type} (sch : Scheduler)
  (h : (e : E.I) → StateT Sg (ctreeW.{0,0} W Bn) (E.O e))

/-- Rocq `pool_equ ts ts'` hypothesis, stated pointwise. -/
theorem interp_schedule_fair_equ (n : Nat) (ts ts' : Pool E Bn n) (focus : Option (Fin n))
    (st : sch.sched_state) (σ : Sg) (hts : ∀ i : Fin n, ts[i] = ts'[i]) :
    interp_schedule_fair sch h n ts focus st σ = interp_schedule_fair sch h n ts' focus st σ := by
  rw [Vector.ext fun i hi => hts ⟨i, hi⟩]

theorem interp_schedule_fair_empty_observe (ts : Pool E Bn 0) (st : sch.sched_state) (σ : Sg) :
    (interp_schedule_fair sch h 0 ts none st σ).observe = .ret (⟨⟩, σ) := by
  rw [interp_schedule_fair, observe_interp_stateL, schedule_policy_empty_none]

theorem interp_schedule_fair_empty (ts : Pool E Bn 0) (st : sch.sched_state) (σ : Sg) :
    interp_schedule_fair sch h 0 ts none st σ ~
      (pure (⟨⟩, σ) : ctreeW.{0,1} (W ⊕ Nat) Bn (PUnit.{2} × Sg)) :=
  equ_sbisim (equ_of_observe_eq (interp_schedule_fair_empty_observe sch h ts st σ))

/-! ### Exact observations and structural node equations -/

theorem interp_schedule_fair_ret_observe (n : Nat) (ts : Pool E Bn (n + 1)) (i : Fin (n + 1))
    (st : sch.sched_state) (σ : Sg) (hobs : ts[i].observe = .ret ⟨⟩) :
    (interp_schedule_fair sch h (n + 1) ts (some i) st σ).observe =
      .guard (interp_schedule_fair sch h n (ts.eraseIdx i) none st σ) := by
  rw [interp_schedule_fair, observe_interp_stateL, schedule_policy_focused_ret sch n ts i st hobs]
  rfl

theorem interp_schedule_fair_ret_exact (n : Nat) (ts : Pool E Bn (n + 1)) (i : Fin (n + 1))
    (st : sch.sched_state) (σ : Sg) (hobs : ts[i].observe = .ret ⟨⟩) :
    interp_schedule_fair sch h (n + 1) ts (some i) st σ ≅
      .guard (interp_schedule_fair sch h n (ts.eraseIdx i) none st σ) :=
  equ_of_observe_eq (interp_schedule_fair_ret_observe sch h n ts i st σ hobs)

theorem interp_schedule_fair_guard_observe (n : Nat) (ts : Pool E Bn (n + 1)) (i : Fin (n + 1))
    (t : Thread E Bn) (st : sch.sched_state) (σ : Sg) (hobs : ts[i].observe = .guard t) :
    (interp_schedule_fair sch h (n + 1) ts (some i) st σ).observe =
      .guard (interp_schedule_fair sch h (n + 1) (ts.set i t) (some i) st σ) := by
  rw [interp_schedule_fair, observe_interp_stateL, schedule_policy_focused_guard sch n ts i t st hobs]
  rfl

theorem interp_schedule_fair_guard_exact (n : Nat) (ts : Pool E Bn (n + 1)) (i : Fin (n + 1))
    (t : Thread E Bn) (st : sch.sched_state) (σ : Sg) (hobs : ts[i].observe = .guard t) :
    interp_schedule_fair sch h (n + 1) ts (some i) st σ ≅
      .guard (interp_schedule_fair sch h (n + 1) (ts.set i t) (some i) st σ) :=
  equ_of_observe_eq (interp_schedule_fair_guard_observe sch h n ts i t st σ hobs)

theorem interp_schedule_fair_step_observe (n : Nat) (ts : Pool E Bn (n + 1)) (i : Fin (n + 1))
    (t : Thread E Bn) (st : sch.sched_state) (σ : Sg) (hobs : ts[i].observe = .step t) :
    (interp_schedule_fair sch h (n + 1) ts (some i) st σ).observe =
      .step (guards 2 (interp_schedule_fair sch h (n + 1) (ts.set i t) (some i) st σ)) := by
  rw [interp_schedule_fair, observe_interp_stateL, schedule_policy_focused_step sch n ts i t st hobs]
  rfl

theorem interp_schedule_fair_step_exact (n : Nat) (ts : Pool E Bn (n + 1)) (i : Fin (n + 1))
    (t : Thread E Bn) (st : sch.sched_state) (σ : Sg) (hobs : ts[i].observe = .step t) :
    interp_schedule_fair sch h (n + 1) ts (some i) st σ ≅
      .step (guards 2 (interp_schedule_fair sch h (n + 1) (ts.set i t) (some i) st σ)) :=
  equ_of_observe_eq (interp_schedule_fair_step_observe sch h n ts i t st σ hobs)

theorem interp_schedule_fair_br_observe (n : Nat) (ts : Pool E Bn (n + 1)) (i : Fin (n + 1))
    {c : Bn.I} (k : Bn.O c → Thread E Bn) (st : sch.sched_state) (σ : Sg)
    (hobs : ts[i].observe = .br c k) :
    (interp_schedule_fair sch h (n + 1) ts (some i) st σ).observe =
      .br c fun j => guards 2 (interp_schedule_fair sch h (n + 1) (ts.set i (k j)) (some i) st σ) := by
  rw [interp_schedule_fair, observe_interp_stateL, schedule_policy_focused_br sch n ts i k st hobs]
  rfl

/-- The event-only property: a thread-internal branch is kept as is. -/
theorem interp_schedule_fair_br (n : Nat) (ts : Pool E Bn (n + 1)) (i : Fin (n + 1))
    {c : Bn.I} (k : Bn.O c → Thread E Bn) (st : sch.sched_state) (σ : Sg)
    (hobs : ts[i].observe = .br c k) :
    interp_schedule_fair sch h (n + 1) ts (some i) st σ ≅
      .br c fun j => guards 2 (interp_schedule_fair sch h (n + 1) (ts.set i (k j)) (some i) st σ) :=
  equ_of_observe_eq (interp_schedule_fair_br_observe sch h n ts i k st σ hobs)

theorem interp_schedule_fair_yield_observe (n : Nat) (ts : Pool E Bn (n + 1)) (i : Fin (n + 1))
    (k : PUnit → Thread E Bn) (st : sch.sched_state) (σ : Sg)
    (hobs : ts[i].observe = .vis (.inl ⟨⟩) k) :
    (interp_schedule_fair sch h (n + 1) ts (some i) st σ).observe =
      .guard (interp_schedule_fair sch h (n + 1) (ts.set i (k ⟨⟩)) none st σ) := by
  rw [interp_schedule_fair, observe_interp_stateL, schedule_policy_focused_yield sch n ts i k st hobs]
  rfl

theorem interp_schedule_fair_yield_exact (n : Nat) (ts : Pool E Bn (n + 1)) (i : Fin (n + 1))
    (k : PUnit → Thread E Bn) (st : sch.sched_state) (σ : Sg)
    (hobs : ts[i].observe = .vis (.inl ⟨⟩) k) :
    interp_schedule_fair sch h (n + 1) ts (some i) st σ ≅
      .guard (interp_schedule_fair sch h (n + 1) (ts.set i (k ⟨⟩)) none st σ) :=
  equ_of_observe_eq (interp_schedule_fair_yield_observe sch h n ts i k st σ hobs)

theorem interp_schedule_fair_fork_observe (n : Nat) (ts : Pool E Bn (n + 1)) (i : Fin (n + 1))
    (k : Bool → Thread E Bn) (st : sch.sched_state) (σ : Sg)
    (hobs : ts[i].observe = .vis (.inr (.inl ⟨⟩)) k) :
    (interp_schedule_fair sch h (n + 1) ts (some i) st σ).observe =
      .guard (interp_schedule_fair sch h (n + 2) (Vector.cons (k true) (ts.set i (k false)))
        (some i.succ) st σ) := by
  rw [interp_schedule_fair, observe_interp_stateL, schedule_policy_focused_fork sch n ts i k st hobs]
  rfl

theorem interp_schedule_fair_fork_exact (n : Nat) (ts : Pool E Bn (n + 1)) (i : Fin (n + 1))
    (k : Bool → Thread E Bn) (st : sch.sched_state) (σ : Sg)
    (hobs : ts[i].observe = .vis (.inr (.inl ⟨⟩)) k) :
    interp_schedule_fair sch h (n + 1) ts (some i) st σ ≅
      .guard (interp_schedule_fair sch h (n + 2) (Vector.cons (k true) (ts.set i (k false)))
        (some i.succ) st σ) :=
  equ_of_observe_eq (interp_schedule_fair_fork_observe sch h n ts i k st σ hobs)

theorem interp_schedule_fair_user_observe (n : Nat) (ts : Pool E Bn (n + 1)) (i : Fin (n + 1))
    (e : E.I) (k : E.O e → Thread E Bn) (st : sch.sched_state) (σ : Sg)
    (hobs : ts[i].observe = .vis (.inr (.inr e)) k) :
    (interp_schedule_fair sch h (n + 1) ts (some i) st σ).observe =
      (CTree.lift (translate relabel_log (h e σ)) >>= fun p =>
        guards 2 (interp_schedule_fair sch h (n + 1) (ts.set i (k p.down.1)) (some i) st p.down.2)).observe := by
  rw [interp_schedule_fair, observe_interp_stateL,
    schedule_policy_focused_user_event sch n ts i e k st hobs]
  rfl

theorem interp_schedule_fair_user_exact (n : Nat) (ts : Pool E Bn (n + 1)) (i : Fin (n + 1))
    (e : E.I) (k : E.O e → Thread E Bn) (st : sch.sched_state) (σ : Sg)
    (hobs : ts[i].observe = .vis (.inr (.inr e)) k) :
    interp_schedule_fair sch h (n + 1) ts (some i) st σ ≅
      (CTree.lift (translate relabel_log (h e σ)) >>= fun p =>
        guards 2 (interp_schedule_fair sch h (n + 1) (ts.set i (k p.down.1)) (some i) st p.down.2)) :=
  equ_of_observe_eq (interp_schedule_fair_user_observe sch h n ts i e k st σ hobs)

theorem interp_schedule_fair_stuck_observe (n : Nat) (ts : Pool E Bn (n + 1)) (i : Fin (n + 1))
    (st : sch.sched_state) (σ : Sg) (hobs : ts[i].observe = .stuck) :
    (interp_schedule_fair sch h (n + 1) ts (some i) st σ).observe = .stuck := by
  rw [interp_schedule_fair, observe_interp_stateL, schedule_policy_focused_stuck sch n ts i st hobs]

theorem interp_schedule_fair_stuck (n : Nat) (ts : Pool E Bn (n + 1)) (i : Fin (n + 1))
    (st : sch.sched_state) (σ : Sg) (hstuck : ts[i] = .stuck) :
    interp_schedule_fair sch h (n + 1) ts (some i) st σ ≅ .stuck :=
  equ_of_observe_eq (interp_schedule_fair_stuck_observe sch h n ts i st σ (by rw [hstuck]; rfl))

/-! ### Node equations up to strong bisimulation -/

theorem interp_schedule_fair_ret (n : Nat) (ts : Pool E Bn (n + 1)) (i : Fin (n + 1))
    (st : sch.sched_state) (σ : Sg) (hobs : ts[i].observe = .ret ⟨⟩) :
    interp_schedule_fair sch h (n + 1) ts (some i) st σ ~
      interp_schedule_fair sch h n (ts.eraseIdx i) none st σ :=
  sbisim_trans (equ_sbisim (interp_schedule_fair_ret_exact sch h n ts i st σ hobs)) (sb_guard _)

theorem interp_schedule_fair_guard (n : Nat) (ts : Pool E Bn (n + 1)) (i : Fin (n + 1))
    (t : Thread E Bn) (st : sch.sched_state) (σ : Sg) (hobs : ts[i].observe = .guard t) :
    interp_schedule_fair sch h (n + 1) ts (some i) st σ ~
      interp_schedule_fair sch h (n + 1) (ts.set i t) (some i) st σ :=
  sbisim_trans (equ_sbisim (interp_schedule_fair_guard_exact sch h n ts i t st σ hobs)) (sb_guard _)

theorem interp_schedule_fair_step (n : Nat) (ts : Pool E Bn (n + 1)) (i : Fin (n + 1))
    (t : Thread E Bn) (st : sch.sched_state) (σ : Sg) (hobs : ts[i].observe = .step t) :
    interp_schedule_fair sch h (n + 1) ts (some i) st σ ~
      .step (interp_schedule_fair sch h (n + 1) (ts.set i t) (some i) st σ) :=
  sbisim_trans (equ_sbisim (interp_schedule_fair_step_exact sch h n ts i t st σ hobs))
    (sb_step (guards_sbisim 2 _))

theorem interp_schedule_fair_yield (n : Nat) (ts : Pool E Bn (n + 1)) (i : Fin (n + 1))
    (k : PUnit → Thread E Bn) (st : sch.sched_state) (σ : Sg)
    (hobs : ts[i].observe = .vis (.inl ⟨⟩) k) :
    interp_schedule_fair sch h (n + 1) ts (some i) st σ ~
      interp_schedule_fair sch h (n + 1) (ts.set i (k ⟨⟩)) none st σ :=
  sbisim_trans (equ_sbisim (interp_schedule_fair_yield_exact sch h n ts i k st σ hobs)) (sb_guard _)

theorem interp_schedule_fair_fork (n : Nat) (ts : Pool E Bn (n + 1)) (i : Fin (n + 1))
    (k : Bool → Thread E Bn) (st : sch.sched_state) (σ : Sg)
    (hobs : ts[i].observe = .vis (.inr (.inl ⟨⟩)) k) :
    interp_schedule_fair sch h (n + 1) ts (some i) st σ ~
      interp_schedule_fair sch h (n + 2) (Vector.cons (k true) (ts.set i (k false)))
        (some i.succ) st σ :=
  sbisim_trans (equ_sbisim (interp_schedule_fair_fork_exact sch h n ts i k st σ hobs)) (sb_guard _)

theorem interp_schedule_fair_user (n : Nat) (ts : Pool E Bn (n + 1)) (i : Fin (n + 1))
    (e : E.I) (k : E.O e → Thread E Bn) (st : sch.sched_state) (σ : Sg)
    (hobs : ts[i].observe = .vis (.inr (.inr e)) k) :
    interp_schedule_fair sch h (n + 1) ts (some i) st σ ~
      (CTree.lift (translate relabel_log (h e σ)) >>= fun p =>
        interp_schedule_fair sch h (n + 1) (ts.set i (k p.down.1)) (some i) st p.down.2) :=
  sbisim_trans (equ_sbisim (interp_schedule_fair_user_exact sch h n ts i e k st σ hobs))
    (sbisim_bind_eq _ fun _ => guards_sbisim 2 _)

private theorem interp_policy_picks (m : Nat) (slot : Fin (m + 1) → Nat)
    (next : Fin (m + 1) → Completed E Bn) (σ : Sg) :
    interp_stateL (policy_handler h) (br_alts m fun a =>
      .vis (.inr (slot a)) fun _ => .guard (next a)) σ =
    br_alts m fun a => guards (if m = 0 then 0 else 1)
      (.vis (E := writerE (W ⊕ Nat)) (.inr (slot a)) fun _ =>
        guards 2 (interp_stateL (policy_handler h) (next a) σ)) := by
  cases m <;> rfl

theorem interp_schedule_fair_select_observe (n : Nat) (ts : Pool E Bn (n + 1)) (st : sch.sched_state)
    (σ : Sg) :
    (interp_schedule_fair sch h (n + 1) ts none st σ).observe =
      (br_alts (sch.sched_arity n st) fun a => guards (if sch.sched_arity n st = 0 then 0 else 1)
        (.vis (E := writerE (W ⊕ Nat)) (.inr (slot_index (sch.sched_pick n st a).1)) fun _ =>
          guards 2 (interp_schedule_fair sch h (n + 1) ts (some (sch.sched_pick n st a).1)
            (sch.sched_pick n st a).2 σ))).observe := by
  exact (interp_stateL_observe_eq (policy_handler h)
    (u := br_alts (sch.sched_arity n st) fun a =>
      .vis (.inr (slot_index (sch.sched_pick n st a).1)) fun _ =>
        .guard (schedule_policy sch (n + 1) ts (some (sch.sched_pick n st a).1)
          (sch.sched_pick n st a).2))
    (observe_schedule_policy sch (n + 1) ts none st) σ).trans
      (congrArg CTree.observe (interp_policy_picks h _ _ _ σ))

/-- The scheduling point: the policy's alternatives, each logging its slot and continuing in the
focused pool. -/
theorem interp_schedule_fair_select (n : Nat) (ts : Pool E Bn (n + 1)) (st : sch.sched_state)
    (σ : Sg) :
    interp_schedule_fair sch h (n + 1) ts none st σ ~
      br_alts (sch.sched_arity n st) fun a =>
        .vis (E := writerE (W ⊕ Nat)) (.inr (slot_index (sch.sched_pick n st a).1)) fun _ =>
          interp_schedule_fair sch h (n + 1) ts (some (sch.sched_pick n st a).1)
            (sch.sched_pick n st a).2 σ := by
  refine sbisim_trans (equ_sbisim (equ_of_observe_eq
    (interp_schedule_fair_select_observe sch h n ts st σ))) (br_alts_sbisim _ fun a => ?_)
  exact sbisim_trans (guards_sbisim _ _) (sb_vis _ fun _ => guards_sbisim 2 _)

/-- Keep one scheduler continuation fixed while interpreting a raw user event. -/
@[grind =>] theorem interp_schedule_fair_user_bind (n : Nat) (ts : Pool E Bn (n + 1))
    (i : Fin (n + 1)) (t : Thread E Bn) (e : E.I) (k : E.O e → Thread E Bn)
    (st : sch.sched_state) (σ : Sg)
    (hnode : t = .vis (.inr (.inr e)) k) :
    interp_schedule_fair sch h (n + 1) (ts.set i t) (some i) st σ ~
      (CTree.lift (translate relabel_log (h e σ)) >>= fun p =>
        interp_schedule_fair sch h (n + 1) (ts.set i (k p.down.1)) (some i) st p.down.2) := by
  subst hnode
  have := interp_schedule_fair_user sch h n (ts.set i (.vis (.inr (.inr e)) k)) i e k st σ
    (by simp)
  simpa only [Vector.set_set] using this

/-! The focused-slot laws with the slot written by `set`, as the runner equations meet them. -/

@[grind .] theorem interp_schedule_fair_yield_set (n : Nat) (ts : Pool E Bn (n + 1))
    (i : Fin (n + 1)) (k : PUnit → Thread E Bn) (st : sch.sched_state) (σ : Sg) :
    interp_schedule_fair sch h (n + 1) (ts.set i (.vis (.inl ⟨⟩) k)) (some i) st σ ~
      interp_schedule_fair sch h (n + 1) (ts.set i (k ⟨⟩)) none st σ := by
  have hy := interp_schedule_fair_yield sch h n (ts.set i (.vis (.inl ⟨⟩) k)) i k st σ
    (by rw [Fin.getElem_fin, Vector.getElem_set_self]; rfl)
  rwa [Vector.set_set] at hy

@[grind .] theorem interp_schedule_fair_fork_set (n : Nat) (ts : Pool E Bn (n + 1))
    (i : Fin (n + 1)) (k : Bool → Thread E Bn) (st : sch.sched_state) (σ : Sg) :
    interp_schedule_fair sch h (n + 1) (ts.set i (.vis (.inr (.inl ⟨⟩)) k)) (some i) st σ ~
      interp_schedule_fair sch h (n + 2) (Vector.cons (k true) (ts.set i (k false)))
        (some i.succ) st σ := by
  have hf := interp_schedule_fair_fork sch h n (ts.set i (.vis (.inr (.inl ⟨⟩)) k)) i k st σ
    (by rw [Fin.getElem_fin, Vector.getElem_set_self]; rfl)
  rwa [Vector.set_set] at hf

theorem interp_schedule_fair_stuck_set (n : Nat) (ts : Pool E Bn (n + 1))
    (i : Fin (n + 1)) (st : sch.sched_state) (σ : Sg) :
    interp_schedule_fair sch h (n + 1) (ts.set i .stuck) (some i) st σ ≅ .stuck :=
  interp_schedule_fair_stuck sch h n _ i st σ (by rw [Fin.getElem_fin, Vector.getElem_set_self])

/-! ### Focused-slot congruence -/

theorem segment_fair_replace_equ (n : Nat) (ts : Pool E Bn (n + 1)) (i : Fin (n + 1))
    (t u : Thread E Bn) (focus : Option (Fin (n + 1))) (st : sch.sched_state) (σ : Sg)
    (heq : t = u) :
    interp_schedule_fair sch h (n + 1) (ts.set i t) focus st σ ~
      interp_schedule_fair sch h (n + 1) (ts.set i u) focus st σ := by
  subst heq; exact sbisim_refl _

theorem segment_fair_focused_guard (n : Nat) (ts : Pool E Bn (n + 1)) (i : Fin (n + 1))
    (t : Thread E Bn) (st : sch.sched_state) (σ : Sg) :
    interp_schedule_fair sch h (n + 1) (ts.set i (.guard t)) (some i) st σ ~
      interp_schedule_fair sch h (n + 1) (ts.set i t) (some i) st σ := by
  have := interp_schedule_fair_guard sch h n (ts.set i (.guard t)) i t st σ (by simp)
  simpa only [Vector.set_set] using this

end FairInterpretation

/-- A standalone thread interpreted through the policy handler is the relabelled plain
interpretation: the policy handler only relabels user-event responses. -/
theorem interp_state_policy_translate {E : Effect.{0}} {W Sg X : Type}
    (h : (e : E.I) → StateT Sg (ctreeW.{0,0} W Bn) (E.O e)) (u : CTree.{0,0} E Bn X) (σ : Sg) :
    interp_state (policy_handler h)
        (translate (fun e => (⟨.inl e, id⟩ : (f : (E ⊕ₑ schedE).I) × ((E ⊕ₑ schedE).O f → E.O e)))
          u) σ =
      translate relabel_log (interp_state h u σ) := by
  induction u generalizing σ <;> try rfl
  case step | guard | vis | br =>
    simp only [translate_step, translate_guard, translate_vis, translate_br,
      interp_state_step, interp_state_guard, interp_state_vis, interp_state_br, CTree.branch',
      CTree.br', br_bind, pure_bind', policy_handler, id_eq, translate_bind, *]
  case iter i st ih =>
    simp only [translate_iter, interp_state_iter, translate_map, ih]

end Tisl.Yield
