/- SPDX-License-Identifier: MIT -/
module

public import Logic.Yield.Mod
public import Logic.Interp.State

/-!
# Nondeterministic scheduling interpretation

The native pool scheduler records each selected slot. This program-only view projects that
observation to one silent step, then interprets user effects with an arbitrary state handler
(← `CTree/Interp/Yield/Nondeterministic.v`).
-/

@[expose] public section
namespace Tisl.Yield
open CTree CTree.FixedPoint
open Event (Effect)

section NondeterministicInterpretation
variable {E F B : Effect.{0}} [Bn -< B] {Sg : Type}

/-- Schedule nondeterministically, project selections to silent steps, interpret user effects. -/
def interp_schedule_nd (handler : (e : E.I) → StateT Sg (CTree.{0,0} F B) (E.O e)) (n : Nat)
    (ts : Pool E B n) (focus : Option (Fin n)) (σ : Sg) : CTree.{0,1} F B (PUnit.{2} × Sg) :=
  interp_stateL handler (project_scheduled (schedule n ts focus)) σ

variable (handler : (e : E.I) → StateT Sg (CTree.{0,0} F B) (E.O e))

/-- Rocq `pool_equ ts ts'` hypothesis, stated pointwise. -/
theorem interp_schedule_nd_equ (n : Nat) (ts ts' : Pool E B n) (focus : Option (Fin n)) (σ : Sg)
    (hts : ∀ i : Fin n, ts[i] = ts'[i]) :
    interp_schedule_nd handler n ts focus σ = interp_schedule_nd handler n ts' focus σ := by
  rw [Vector.ext fun i hi => hts ⟨i, hi⟩]

private theorem nd_observe_head {n : Nat} {ts : Pool E B n} {focus : Option (Fin n)}
    (σ : Sg) {o : CTreeF.{0,1,_} (E ⊕ₑ schedE) B PUnit.{2} (Completed E B)}
    (ho : (schedule n ts focus).observe = o) :
    (interp_schedule_nd handler n ts focus σ).observe =
      (interp_stateL handler (project_scheduled o.toTree) σ).observe :=
  interp_stateL_observe_eq handler (project_scheduled_observe_eq (ho.trans (observe_toTree o).symm)) σ

theorem interp_schedule_nd_empty_observe (ts : Pool E B 0) (σ : Sg) :
    (interp_schedule_nd handler 0 ts none σ).observe = .ret (⟨⟩, σ) :=
  nd_observe_head handler σ (schedule_empty_none ts)

theorem interp_schedule_nd_empty_exact (ts : Pool E B 0) (σ : Sg) :
    interp_schedule_nd handler 0 ts none σ ≅ pure (⟨⟩, σ) :=
  equ_of_observe_eq (interp_schedule_nd_empty_observe handler ts σ)

/-- Any zero-length pool, not only the literal empty vector: removing the last slot yields an
abstract `ts.eraseIdx i` of length zero. -/
theorem interp_schedule_nd_empty (ts : Pool E B 0) (σ : Sg) :
    interp_schedule_nd handler 0 ts none σ ~ (pure (⟨⟩, σ) : CTree.{0,1} F B (PUnit.{2} × Sg)) :=
  equ_sbisim (interp_schedule_nd_empty_exact handler ts σ)

theorem interp_schedule_nd_ret_observe (n : Nat) (ts : Pool E B (n + 1)) (i : Fin (n + 1))
    (σ : Sg) (hobs : ts[i].observe = .ret ⟨⟩) :
    (interp_schedule_nd handler (n + 1) ts (some i) σ).observe =
      .guard (interp_schedule_nd handler n (ts.eraseIdx i) none σ) :=
  nd_observe_head handler σ (schedule_focused_ret n ts i hobs)

theorem interp_schedule_nd_ret_exact (n : Nat) (ts : Pool E B (n + 1)) (i : Fin (n + 1))
    (σ : Sg) (hobs : ts[i].observe = .ret ⟨⟩) :
    interp_schedule_nd handler (n + 1) ts (some i) σ ≅
      .guard (interp_schedule_nd handler n (ts.eraseIdx i) none σ) :=
  equ_of_observe_eq (interp_schedule_nd_ret_observe handler n ts i σ hobs)

theorem interp_schedule_nd_ret (n : Nat) (ts : Pool E B (n + 1)) (i : Fin (n + 1)) (σ : Sg)
    (hobs : ts[i].observe = .ret ⟨⟩) :
    interp_schedule_nd handler (n + 1) ts (some i) σ ~
      interp_schedule_nd handler n (ts.eraseIdx i) none σ :=
  sbisim_equ_l (interp_schedule_nd_ret_exact handler n ts i σ hobs) (sb_guard _)

theorem interp_schedule_nd_guard_observe (n : Nat) (ts : Pool E B (n + 1)) (i : Fin (n + 1))
    (t : Thread E B) (σ : Sg) (hobs : ts[i].observe = .guard t) :
    (interp_schedule_nd handler (n + 1) ts (some i) σ).observe =
      .guard (interp_schedule_nd handler (n + 1) (ts.set i t) (some i) σ) :=
  nd_observe_head handler σ (schedule_focused_guard n ts i t hobs)

theorem interp_schedule_nd_guard_exact (n : Nat) (ts : Pool E B (n + 1)) (i : Fin (n + 1))
    (t : Thread E B) (σ : Sg) (hobs : ts[i].observe = .guard t) :
    interp_schedule_nd handler (n + 1) ts (some i) σ ≅
      .guard (interp_schedule_nd handler (n + 1) (ts.set i t) (some i) σ) :=
  equ_of_observe_eq (interp_schedule_nd_guard_observe handler n ts i t σ hobs)

theorem interp_schedule_nd_guard (n : Nat) (ts : Pool E B (n + 1)) (i : Fin (n + 1))
    (t : Thread E B) (σ : Sg) (hobs : ts[i].observe = .guard t) :
    interp_schedule_nd handler (n + 1) ts (some i) σ ~
      interp_schedule_nd handler (n + 1) (ts.set i t) (some i) σ :=
  sbisim_equ_l (interp_schedule_nd_guard_exact handler n ts i t σ hobs) (sb_guard _)

theorem interp_schedule_nd_step_observe (n : Nat) (ts : Pool E B (n + 1)) (i : Fin (n + 1))
    (t : Thread E B) (σ : Sg) (hobs : ts[i].observe = .step t) :
    (interp_schedule_nd handler (n + 1) ts (some i) σ).observe =
      .step (guards 3 (interp_schedule_nd handler (n + 1) (ts.set i t) (some i) σ)) :=
  nd_observe_head handler σ (schedule_focused_step n ts i t hobs)

theorem interp_schedule_nd_step_exact (n : Nat) (ts : Pool E B (n + 1)) (i : Fin (n + 1))
    (t : Thread E B) (σ : Sg) (hobs : ts[i].observe = .step t) :
    interp_schedule_nd handler (n + 1) ts (some i) σ ≅
      .step (guards 3 (interp_schedule_nd handler (n + 1) (ts.set i t) (some i) σ)) :=
  equ_of_observe_eq (interp_schedule_nd_step_observe handler n ts i t σ hobs)

/-- A visible step of the focused thread is one visible step of the pool. -/
theorem interp_schedule_nd_step (n : Nat) (ts : Pool E B (n + 1)) (i : Fin (n + 1))
    (t : Thread E B) (σ : Sg) (hobs : ts[i].observe = .step t) :
    interp_schedule_nd handler (n + 1) ts (some i) σ ~
      .step (interp_schedule_nd handler (n + 1) (ts.set i t) (some i) σ) :=
  sbisim_equ_l (interp_schedule_nd_step_exact handler n ts i t σ hobs) (sb_step (guards_sbisim 3 _))

theorem interp_schedule_nd_br_observe (n : Nat) (ts : Pool E B (n + 1)) (i : Fin (n + 1))
    {c : B.I} (k : B.O c → Thread E B) (σ : Sg) (hobs : ts[i].observe = .br c k) :
    (interp_schedule_nd handler (n + 1) ts (some i) σ).observe =
      .br c fun x => guards 3 (interp_schedule_nd handler (n + 1) (ts.set i (k x)) (some i) σ) :=
  nd_observe_head handler σ (schedule_focused_br n ts i k hobs)

theorem interp_schedule_nd_br_exact (n : Nat) (ts : Pool E B (n + 1)) (i : Fin (n + 1))
    {c : B.I} (k : B.O c → Thread E B) (σ : Sg) (hobs : ts[i].observe = .br c k) :
    interp_schedule_nd handler (n + 1) ts (some i) σ ≅
      .br c fun x => guards 3 (interp_schedule_nd handler (n + 1) (ts.set i (k x)) (some i) σ) :=
  equ_of_observe_eq (interp_schedule_nd_br_observe handler n ts i k σ hobs)

/-- Program choices remain choices and do not select another pool slot. -/
theorem interp_schedule_nd_br (n : Nat) (ts : Pool E B (n + 1)) (i : Fin (n + 1)) {c : B.I}
    (k : B.O c → Thread E B) (σ : Sg) (hobs : ts[i].observe = .br c k) :
    interp_schedule_nd handler (n + 1) ts (some i) σ ~
      .br c fun x => interp_schedule_nd handler (n + 1) (ts.set i (k x)) (some i) σ :=
  sbisim_equ_l (interp_schedule_nd_br_exact handler n ts i k σ hobs)
    (sb_br_id _ _ _ fun _ => guards_sbisim 3 _)

theorem interp_schedule_nd_yield_observe (n : Nat) (ts : Pool E B (n + 1)) (i : Fin (n + 1))
    (k : PUnit → Thread E B) (σ : Sg) (hobs : ts[i].observe = .vis (.inl ⟨⟩) k) :
    (interp_schedule_nd handler (n + 1) ts (some i) σ).observe =
      .guard (interp_schedule_nd handler (n + 1) (ts.set i (k ⟨⟩)) none σ) :=
  nd_observe_head handler σ (schedule_focused_yield n ts i k hobs)

theorem interp_schedule_nd_yield_exact (n : Nat) (ts : Pool E B (n + 1)) (i : Fin (n + 1))
    (k : PUnit → Thread E B) (σ : Sg) (hobs : ts[i].observe = .vis (.inl ⟨⟩) k) :
    interp_schedule_nd handler (n + 1) ts (some i) σ ≅
      .guard (interp_schedule_nd handler (n + 1) (ts.set i (k ⟨⟩)) none σ) :=
  equ_of_observe_eq (interp_schedule_nd_yield_observe handler n ts i k σ hobs)

theorem interp_schedule_nd_yield (n : Nat) (ts : Pool E B (n + 1)) (i : Fin (n + 1))
    (k : PUnit → Thread E B) (σ : Sg) (hobs : ts[i].observe = .vis (.inl ⟨⟩) k) :
    interp_schedule_nd handler (n + 1) ts (some i) σ ~
      interp_schedule_nd handler (n + 1) (ts.set i (k ⟨⟩)) none σ :=
  sbisim_equ_l (interp_schedule_nd_yield_exact handler n ts i k σ hobs) (sb_guard _)

theorem interp_schedule_nd_select_zero_observe (ts : Pool E B 1) (σ : Sg) :
    (interp_schedule_nd handler 1 ts none σ).observe =
      .step (guards 3 (interp_schedule_nd handler 1 ts (some 0) σ)) :=
  nd_observe_head handler σ (ts := ts) (focus := none)
    (observe_schedule_policy nd_scheduler 1 ts none ⟨⟩)

theorem interp_schedule_nd_select_zero_exact (ts : Pool E B 1) (σ : Sg) :
    interp_schedule_nd handler 1 ts none σ ≅
      .step (guards 3 (interp_schedule_nd handler 1 ts (some 0) σ)) :=
  equ_of_observe_eq (interp_schedule_nd_select_zero_observe handler ts σ)

theorem interp_schedule_nd_select_succ_observe (n : Nat) (ts : Pool E B (n + 2)) (σ : Sg) :
    (interp_schedule_nd handler (n + 2) ts none σ).observe =
      (CTree.brn (n + 2) fun i =>
        guards 2 (.step (guards 3 (interp_schedule_nd handler (n + 2) ts (some i) σ)))).observe :=
  nd_observe_head handler σ (ts := ts) (focus := none)
    (observe_schedule_policy nd_scheduler (n + 2) ts none ⟨⟩)

theorem interp_schedule_nd_select_succ_exact (n : Nat) (ts : Pool E B (n + 2)) (σ : Sg) :
    interp_schedule_nd handler (n + 2) ts none σ ≅
      CTree.brn (n + 2) fun i =>
        guards 2 (.step (guards 3 (interp_schedule_nd handler (n + 2) ts (some i) σ))) :=
  equ_of_observe_eq (interp_schedule_nd_select_succ_observe handler n ts σ)

/-- The uniform visible-choice law, also at the singleton boundary (needs a lawful `Bn -< B` so
that the one-way branch of `brSn 1` is inhabited). -/
theorem interp_schedule_nd_select [LawfulSubeffect Bn B] (n : Nat) (ts : Pool E B (n + 1))
    (σ : Sg) :
    interp_schedule_nd handler (n + 1) ts none σ ~
      CTree.brSn (n + 1) fun i => interp_schedule_nd handler (n + 1) ts (some i) σ := by
  cases n with
  | zero =>
    apply sbisim_equ_l (interp_schedule_nd_select_zero_exact handler ts σ)
    simp only [CTree.brSn, CTree.brS', CTree.br']
    obtain ⟨y, -⟩ := LawfulSubeffect.map_surj (E₁ := Bn) (E₂ := B) (⟨1⟩ : Bn.I) ⟨0⟩
    refine sbisim_symm (sb_br_l _ y _ _ fun x => ?_)
    rw [fin1_eq ((Event.Subeffect.map (E₁ := Bn) (E₂ := B) (⟨1⟩ : Bn.I)).2 x).down]
    exact sb_step (sbisim_symm (guards_sbisim 3 _))
  | succ m =>
    apply sbisim_equ_l (interp_schedule_nd_select_succ_exact handler m ts σ)
    exact sb_br_id _ _ _ fun _ => sb_guard_l (sb_guard_l (sb_step (guards_sbisim 3 _)))

theorem interp_schedule_nd_fork_observe (n : Nat) (ts : Pool E B (n + 1)) (i : Fin (n + 1))
    (k : Bool → Thread E B) (σ : Sg) (hobs : ts[i].observe = .vis (.inr (.inl ⟨⟩)) k) :
    (interp_schedule_nd handler (n + 1) ts (some i) σ).observe =
      .guard (interp_schedule_nd handler (n + 2) (Vector.cons (k true) (ts.set i (k false)))
        (some i.succ) σ) :=
  nd_observe_head handler σ (schedule_focused_fork n ts i k hobs)

theorem interp_schedule_nd_fork_exact (n : Nat) (ts : Pool E B (n + 1)) (i : Fin (n + 1))
    (k : Bool → Thread E B) (σ : Sg) (hobs : ts[i].observe = .vis (.inr (.inl ⟨⟩)) k) :
    interp_schedule_nd handler (n + 1) ts (some i) σ ≅
      .guard (interp_schedule_nd handler (n + 2) (Vector.cons (k true) (ts.set i (k false)))
        (some i.succ) σ) :=
  equ_of_observe_eq (interp_schedule_nd_fork_observe handler n ts i k σ hobs)

theorem interp_schedule_nd_fork (n : Nat) (ts : Pool E B (n + 1)) (i : Fin (n + 1))
    (k : Bool → Thread E B) (σ : Sg) (hobs : ts[i].observe = .vis (.inr (.inl ⟨⟩)) k) :
    interp_schedule_nd handler (n + 1) ts (some i) σ ~
      interp_schedule_nd handler (n + 2) (Vector.cons (k true) (ts.set i (k false)))
        (some i.succ) σ :=
  sbisim_equ_l (interp_schedule_nd_fork_exact handler n ts i k σ hobs) (sb_guard _)

theorem interp_schedule_nd_user_observe (n : Nat) (ts : Pool E B (n + 1)) (i : Fin (n + 1))
    (e : E.I) (k : E.O e → Thread E B) (σ : Sg) (hobs : ts[i].observe = .vis (.inr (.inr e)) k) :
    (interp_schedule_nd handler (n + 1) ts (some i) σ).observe =
      (CTree.lift (handler e σ) >>= fun p =>
        guards 3 (interp_schedule_nd handler (n + 1) (ts.set i (k p.down.1)) (some i) p.down.2)).observe :=
  nd_observe_head handler σ (schedule_focused_user_event n ts i e k hobs)

theorem interp_schedule_nd_user_exact (n : Nat) (ts : Pool E B (n + 1)) (i : Fin (n + 1))
    (e : E.I) (k : E.O e → Thread E B) (σ : Sg) (hobs : ts[i].observe = .vis (.inr (.inr e)) k) :
    interp_schedule_nd handler (n + 1) ts (some i) σ ≅
      CTree.lift (handler e σ) >>= fun p =>
        guards 3 (interp_schedule_nd handler (n + 1) (ts.set i (k p.down.1)) (some i) p.down.2) :=
  equ_of_observe_eq (interp_schedule_nd_user_observe handler n ts i e k σ hobs)

theorem interp_schedule_nd_user (n : Nat) (ts : Pool E B (n + 1)) (i : Fin (n + 1)) (e : E.I)
    (k : E.O e → Thread E B) (σ : Sg) (hobs : ts[i].observe = .vis (.inr (.inr e)) k) :
    interp_schedule_nd handler (n + 1) ts (some i) σ ~
      (CTree.lift (handler e σ) >>= fun p =>
        interp_schedule_nd handler (n + 1) (ts.set i (k p.down.1)) (some i) p.down.2) :=
  sbisim_equ_l (interp_schedule_nd_user_exact handler n ts i e k σ hobs)
    (sbisim_bind_eq _ fun _ => guards_sbisim 3 _)

theorem interp_schedule_nd_stuck_observe (n : Nat) (ts : Pool E B (n + 1)) (i : Fin (n + 1))
    (σ : Sg) (hobs : ts[i].observe = .stuck) :
    (interp_schedule_nd handler (n + 1) ts (some i) σ).observe = .stuck :=
  nd_observe_head handler σ (schedule_focused_stuck n ts i hobs)

/-- A focused `stuck` slot makes the whole interpreted pool `stuck`; no other slot ever runs. -/
theorem interp_schedule_nd_stuck (n : Nat) (ts : Pool E B (n + 1)) (i : Fin (n + 1)) (σ : Sg)
    (hstuck : ts[i] = .stuck) :
    interp_schedule_nd handler (n + 1) ts (some i) σ ≅ .stuck :=
  equ_of_observe_eq (interp_schedule_nd_stuck_observe handler n ts i σ (by rw [hstuck, observe_stuck]))

/-- Keep one scheduler continuation fixed while interpreting a raw user event. -/
@[grind =>] theorem interp_schedule_nd_user_bind (n : Nat) (ts : Pool E B (n + 1))
    (i : Fin (n + 1)) (t : Thread E B) (e : E.I) (k : E.O e → Thread E B) (σ : Sg)
    (hnode : t = .vis (.inr (.inr e)) k) :
    interp_schedule_nd handler (n + 1) (ts.set i t) (some i) σ ~
      (CTree.lift (interp_state handler (CTree.trigger e : CTree.{0,0} E B (E.O e)) σ) >>= fun p =>
        interp_schedule_nd handler (n + 1) (ts.set i (k p.down.1)) (some i) p.down.2) := by
  subst hnode
  have := interp_schedule_nd_user handler n (ts.set i (.vis (.inr (.inr e)) k)) i e k σ (by simp)
  simp only [Vector.set_set] at this
  refine sbisim_trans this ?_
  rw [interp_state_trigger, lift_bind, bind_assoc]
  exact sbisim_bind_eq _ fun _ => sbisim_symm (sb_guard _)

/-! The focused-slot laws with the slot written by `set`, as the runner equations meet them. -/

@[grind .] theorem interp_schedule_nd_yield_set (n : Nat) (ts : Pool E B (n + 1))
    (i : Fin (n + 1)) (k : PUnit → Thread E B) (σ : Sg) :
    interp_schedule_nd handler (n + 1) (ts.set i (.vis (.inl ⟨⟩) k)) (some i) σ ~
      interp_schedule_nd handler (n + 1) (ts.set i (k ⟨⟩)) none σ := by
  have h := interp_schedule_nd_yield handler n (ts.set i (.vis (.inl ⟨⟩) k)) i k σ
    (by rw [Fin.getElem_fin, Vector.getElem_set_self, observe_vis])
  rwa [Vector.set_set] at h

@[grind .] theorem interp_schedule_nd_fork_set (n : Nat) (ts : Pool E B (n + 1))
    (i : Fin (n + 1)) (k : Bool → Thread E B) (σ : Sg) :
    interp_schedule_nd handler (n + 1) (ts.set i (.vis (.inr (.inl ⟨⟩)) k)) (some i) σ ~
      interp_schedule_nd handler (n + 2) (Vector.cons (k true) (ts.set i (k false)))
        (some i.succ) σ := by
  have h := interp_schedule_nd_fork handler n (ts.set i (.vis (.inr (.inl ⟨⟩)) k)) i k σ
    (by rw [Fin.getElem_fin, Vector.getElem_set_self, observe_vis])
  rwa [Vector.set_set] at h

theorem interp_schedule_nd_stuck_set (n : Nat) (ts : Pool E B (n + 1))
    (i : Fin (n + 1)) (σ : Sg) :
    interp_schedule_nd handler (n + 1) (ts.set i .stuck) (some i) σ ≅ .stuck :=
  interp_schedule_nd_stuck handler n _ i σ (by rw [Fin.getElem_fin, Vector.getElem_set_self])

end NondeterministicInterpretation

/-- The singleton state-update step under `h_stateW`: read the state, write `f` of it, and finish.
Exactly one log of the new state is observable, followed by the return of the emptied pool. -/
theorem interp_schedule_nd_singleton_update {B : Effect.{0}} [Bn -< B] {Sg : Type}
    (f : Sg → Sg) (ts : Pool (stateE Sg) B 1) (σ : Sg)
    (hobs : ts[0].observe = .vis (.inr (.inr StateOp.get)) fun s =>
      .vis (.inr (.inr (StateOp.put (f s)))) fun _ => pure ⟨⟩) :
    interp_schedule_nd (B := B) h_stateW 1 ts (some 0) σ ~
      (log (f σ) >>= fun _ => pure (⟨⟩, f σ) : ctreeW.{0,1} Sg B (PUnit.{2} × Sg)) := by
  refine sbisim_trans (interp_schedule_nd_user h_stateW 0 ts 0 _ _ σ hobs) ?_
  refine sbisim_trans (interp_schedule_nd_user h_stateW 0 _ 0 (StateOp.put (f σ))
    (fun _ => pure ⟨⟩) σ (by simp [Fin.getElem_fin]; rfl)) ?_
  rw [log_vis]
  apply sb_vis
  intro _
  refine sbisim_trans (interp_schedule_nd_ret h_stateW 0 _ 0 (f σ) (by simp)) ?_
  exact interp_schedule_nd_empty h_stateW _ _

end Tisl.Yield
