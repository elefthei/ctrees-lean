/- SPDX-License-Identifier: MIT -/
module

public import Examples.CSL.Queue.Operations

/-!
# Two queues under a nonpreemptive alternating scheduler

A turn is one complete rotation of the queue at `hdr`, its emissions tagged `q`. The cyclic
scheduler alternates between two queues by parity of the turn counter and logs one scheduling
decision after each completed turn (← `examples/CSL/Queue/Alternating.v`).
-/

@[expose] public section
namespace Examples.CSL.Queue.Alternating
open CTree Tisl Tisl.Heap Tisl.Ctx Tisl.CSL Tisl.Yield Examples.CSL.Queue.Representation
  Examples.CSL.Queue.Operations
open Event (Effect)

/-! ## A turn -/

/-- One rotation of the queue at `hdr` tagged `q`, continuing as `kt`. -/
def turnk {X : Type} (q hdr : Nat) (kt : CTree.{0,0} sE Bn X) : CTree.{0,0} sE Bn X :=
  queue_turn (semit q) hdr kt

def turn (q hdr : Nat) : CTree.{0,0} sE Bn PUnit.{1} := turnk q hdr (pure ⟨⟩)

/-- `queue_turn_spec` with tagged observations, for an arbitrary tail. -/
theorem turnk_spec {X : Type} (q hdr a : Nat) (ns : List Nat) (pv : Nat) (vs : List Nat)
    (h allocs : Heap) (ctx : Ctx) (c : Nat) (kt : CTree.{0,0} sE Bn X) :
    qrep hdr (a :: ns) (pv :: vs) h →
    interp_state sh (turnk q hdr kt) ((h, allocs), (ctx, c)) ~
      emit_list (queue_turn_logs (.emit (stamp (q, pv) c)) hdr a (ns.headD 0)
          ((a :: ns).getLastD 0) (h, allocs))
        (interp_state sh kt ((rot_heap hdr a (ns.headD 0) (zof hdr ns) h, allocs), (ctx, c + 1))) :=
  queue_turn_spec (semit q) (fun value index => .emit (stamp (q, value) index))
    (fun _ _ _ _ _ _ => interp_csl_emit _ _ _ _ _) hdr a ns pv vs h allocs ctx c kt

/-! ## The nonpreemptive cyclic scheduler

`n` is the turn counter; each completed turn ends with one logged scheduling decision. -/

/-- Rocq `if Nat.even n then u else v`. -/
def hdrof (u v n : Nat) : Nat := if n % 2 = 0 then u else v

def tagof (n : Nat) : Nat := if n % 2 = 0 then 1 else 2

/-- Queue 2 occupies slot `0`, queue 1 slot `1`. -/
def queue_slot (n : Nat) : Fin 2 := if n % 2 = 0 then 1 else 0

/-- One turn of the queue whose turn it is, then the scheduling decision for the next turn. -/
def sbody (u v n : Nat) : CTree.{0,1} (sE ⊕ₑ schedE) Bn (ULift.{1} Nat ⊕ PUnit.{2}) :=
  CTree.lift (translate (fun e =>
    (⟨.inl e, id⟩ : (f : (sE ⊕ₑ schedE).I) × ((sE ⊕ₑ schedE).O f → sE.O e)))
    (turn (tagof n) (hdrof u v n))) >>= fun _ =>
  .vis (.inr (slot_index (queue_slot (n + 1)))) fun _ => pure (.inl ⟨n + 1⟩)

def sched (u v n : Nat) : CTree.{0,1} (sE ⊕ₑ schedE) Bn PUnit.{2} :=
  .iter (ULift.up.{1} n) fun i => sbody u v i.down

def srun (u v n : Nat) (s : SSig) :
    ctreeW.{0,1} (CSLObs (Nat × Nat) ⊕ Nat) Bn (PUnit.{2} × SSig) :=
  interp_stateL (policy_handler sh) (sched u v n) s

private theorem interp_sbody_turn (u v n : Nat) (s : SSig) :
    interp_stateL (policy_handler sh) (sbody u v n) s ~
      (CTree.lift (translate relabel_log (interp_state sh (turn (tagof n) (hdrof u v n)) s)) >>=
        fun p => .vis (E := writerE (CSLObs (Nat × Nat) ⊕ Nat))
          (.inr (slot_index (queue_slot (n + 1)))) fun _ =>
            pure ((.inl ⟨n + 1⟩ : ULift.{1} Nat ⊕ PUnit.{2}), p.down.2)) := by
  rw [sbody, interp_stateL_bind, ← interp_state_policy_translate]
  simp only [turn, turnk, queue_turn, heap_read, heap_write, semit, CTree.trigger',
    CTree.trigger, CTree.vis', vis_bind, pure_bind', translate_vis, translate_ret, lift_vis,
    interp_state_vis, interp_state_ret, interp_stateL_vis, interp_stateL_ret,
    lift_bind, lift_guard, bind_assoc, guard_bind, policy_handler, sched_handler]
  repeat (refine sbisim_bind_eq _ fun _ => sb_guard_lr ?_)
  exact sb_vis _ fun _ => sb_guard _

/-- One scheduler turn, for either phase. -/
theorem sbody_spec (u v n a : Nat) (ns : List Nat) (pv : Nat) (vs : List Nat) (h allocs : Heap)
    (ctx : Ctx) (c : Nat) :
    qrep (hdrof u v n) (a :: ns) (pv :: vs) h →
    interp_stateL (policy_handler sh) (sbody u v n) ((h, allocs), (ctx, c)) ~
      (emit_list ((queue_turn_logs (.emit (stamp (tagof n, pv) c)) (hdrof u v n) a (ns.headD 0)
            ((a :: ns).getLastD 0) (h, allocs)).map .inl)
        (log (.inr (slot_index (queue_slot (n + 1)))) >>= fun _ =>
          pure ((.inl ⟨n + 1⟩ : ULift.{1} Nat ⊕ PUnit.{2}),
            ((rot_heap (hdrof u v n) a (ns.headD 0) (zof (hdrof u v n) ns) h, allocs),
              (ctx, c + 1))))
        : ctreeW.{0,1} (CSLObs (Nat × Nat) ⊕ Nat) Bn ((ULift.{1} Nat ⊕ PUnit.{2}) × SSig)) := by
  intro Hq
  refine sbisim_trans (interp_sbody_turn u v n _) ?_
  refine sbisim_trans (sbisim_clo_bind_eq (lift_sbisim (translate_sbisim _
    (turnk_spec (tagof n) (hdrof u v n) a ns pv vs h allocs ctx c
      (pure ⟨⟩ : CTree.{0,0} sE Bn PUnit.{1}) Hq))) fun _ => sbisim_refl _) ?_
  rw [translate_emit_list, lift_emit_list, emit_list_bind]
  refine emit_list_sbisim _ ?_
  rw [interp_state_ret, translate_ret, log_vis]
  exact sbisim_refl _

/-- The parity flip: one turn changes whose turn it is (Rocq
`Nat.even (S n) = negb (Nat.even n)`). -/
theorem even_flip (n : Nat) : ((n + 1) % 2 = 0) ↔ ¬ (n % 2 = 0) := by omega

theorem hdrof_even (u v n : Nat) : n % 2 = 0 → hdrof u v n = u := fun h => by simp [hdrof, h]

theorem hdrof_odd (u v n : Nat) : n % 2 = 1 → hdrof u v n = v := fun h => by simp [hdrof, h]

theorem tagof_even (n : Nat) : n % 2 = 0 → tagof n = 1 := fun h => by simp [tagof, h]

theorem tagof_odd (n : Nat) : n % 2 = 1 → tagof n = 2 := fun h => by simp [tagof, h]

/-! ## Observation predicates

Tagged observations are `.emit` of `Indexed (Nat × Nat)`: the payload pairs the queue tag with
the value; a retained observation cannot masquerade as a later one
(`Tisl.indexed_excludes_retained`). -/

theorem turnk_bind {X : Type} (q hdr : Nat) (kt : CTree.{0,0} sE Bn X) :
    turnk q hdr kt = (turn q hdr >>= fun _ => kt) := by
  rw [turn, turnk, turnk, queue_turn_bind, pure_bind']

theorem srun_turn (u v n : Nat) (s : SSig) :
    srun u v n s ~
      (CTree.lift (translate relabel_log (interp_state sh (turn (tagof n) (hdrof u v n)) s)) >>=
        fun p => .vis (E := writerE (CSLObs (Nat × Nat) ⊕ Nat))
          (.inr (slot_index (queue_slot (n + 1)))) fun _ => srun u v (n + 1) p.down.2) := by
  unfold srun sched
  apply sbisim_trans (sbisim_of_observe_eq (interp_stateL_unfold_iter _ _ _ _))
  refine sbisim_trans (sbisim_clo_bind_eq (interp_sbody_turn u v n s) fun _ => sbisim_refl _) ?_
  rw [bind_assoc]
  exact sbisim_bind_eq _ fun _ => sb_vis _ fun _ => sb_guard _

end Examples.CSL.Queue.Alternating
