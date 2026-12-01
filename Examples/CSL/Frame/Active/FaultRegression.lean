/- SPDX-License-Identifier: MIT -/
module

public import Lang.CoCSL.Owned
public import Examples.Scheduling
public import Examples.CSL.Frame.Shared

/-!
# Active separation: fault regression

A write outside the writer's reservation gets stuck in the original runner, and the admission
condition already rejects it (← `examples/CSL/Frame/Active.v`, module `FaultRegression`).
-/

@[expose] public section
namespace Examples.CSL.Frame.Active.FaultRegression
open CTree Tisl Tisl.Heap Tisl.Ctx Tisl.CSL Tisl.Yield Tisl.Pcm CoCSL Examples.Scheduling
open Examples.CSL.Frame.Shared

theorem invalid_write_stuck :
    finish_sample (@log_payload (CSLObs (Nat × Nat))) 1000 []
      (interp_schedule_nd sh 2 #v[denote (.write 1 4), denote (.ret ())] (some 0)
        (region 2 5, ([], 0))) = none := by
  rw [finish_sample_succ, interp_schedule_nd_user_head sh 1 _ 0 (.inl (.write 1 4))
    (fun _ => pure ⟨⟩) _ (congrArg CTree.head (source_raw_write_head 1 4 _))]
  simp only [sh, Event.h_sum]
  rw [heap_handlerW_wr_none _ 1 _ _ _ 4 (by simp [region, hsingle]), lift_stuck, stuck_bind]
  rfl

theorem invalid_write_not_admissible :
    ¬ admissible (.write 1 4) (.ret ()) managed_empty (region 2 5) [] 0 := by
  rintro ⟨-, -, -, -, -, HC, -⟩
  have Hlocal : confined managed_empty (init_local .child (.write 1 4) managed_empty [] 0 false) :=
    confined_equ _ _ _ (project_init_child _ _ _ _ _ _) HC
  have Hselect : Star owned_next (init_local .child (.write 1 4) managed_empty [] 0 false)
      (init_local .child (.write 1 4) managed_empty [] 0 true) :=
    .single ⟨act .child .select, (init_local_select _ _ _ _ _ _ _).2 ⟨rfl, rfl⟩⟩
  exact Hlocal _ Hselect (denote (.write 1 4)) .child (.inl (.write 1 4)) (fun _ => pure ⟨⟩) rfl
    ⟨0, GuardPrefix.of_head (congrArg CTree.head (source_raw_write_head _ _ _))⟩ rfl

end Examples.CSL.Frame.Active.FaultRegression
