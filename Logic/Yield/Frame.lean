/- SPDX-License-Identifier: MIT -/
module

public import Logic.Yield.Policy
public import Logic.Yield.SBisim
public import Logic.CTree.Sim
public import Logic.Interp.Refine

/-!
# Framability through scheduling, projection and translation

Event framability (`Framable`) survives interpretation with framable handler responses, thread
yield/fork erasure, policy scheduling of branch-free framable pools (raw round robin, or any
policy after projecting selections to steps) and event-renaming `translate`
(← `CTree/Interp/Yield/Frame.v`).
-/

@[expose] public section
namespace Tisl.Yield
open CTree CTree.FixedPoint
open Event (Effect)

/-- Lift an event predicate through a left summand; left events are always admitted. -/
def okE_lift {F E : Effect.{u}} (okE : E.I → Prop) : (F ⊕ₑ E).I → Prop
  | .inl _ => True
  | .inr e => okE e

/-- Source thread signatures nest two event lifts. -/
def okE_thread {F G E : Effect.{u}} (okE : E.I → Prop) : (F ⊕ₑ G ⊕ₑ E).I → Prop :=
  okE_lift (okE_lift okE)

/-- Raw policies preserve left-injected source events and accept every selection. -/
def okE_policy {E : Effect.{0}} (okE : E.I → Prop) : (E ⊕ₑ schedE).I → Prop
  | .inl e => okE e
  | .inr _ => True

section InterpFramable
variable {E F B : Effect.{u}} {X : Type (max u v)} {A : E.I → Type (max u v)}
  (h : (e : E.I) → CTree.{u,v} F B (A e)) (dec : ∀ e, A e → E.O e)

theorem guards_to_step_interpWith (t : CTree.{u,v} E B X) (ht : guards_to_step t) :
    guards_to_step (interpWith h dec t) := by
  induction ht with
  | step t q ho => exact .step _ (.guard (interpWith h dec q)) (by rw [observe_interpWith, ho])
  | guard t q ho _ ih => exact .guard _ (interpWith h dec q) (by rw [observe_interpWith, ho]) ih

theorem framable_interpWith (okE : E.I → Prop) (okF : F.I → Prop)
    (Hh : ∀ e, okE e → Framable okF (h e)) :
    ∀ t : CTree.{u,v} E B X, Framable okE t → Framable okF (interpWith h dec t) := by
  coinduction R hR IH
  intro t ht
  have guarded {q} (hq : R q) : R (.guard q) := b_chain hR _ (.guard _ hq : framableF okF R _)
  show framableF okF R (interpWith h dec t).observe
  rw [observe_interpWith]
  have ht := (framable_unfold okE t).1 ht
  generalize t.observe = o at ht ⊢
  cases ht with
  | ret x => exact .ret x
  | stuck => exact .stuck
  | step q hq => exact .step _ (guarded (IH q hq))
  | guard q hq => exact .guard _ (IH q hq)
  | vis e k he hk =>
    exact framable_bind_chain okF (.step hR) (h e) _ (Hh e he) fun a =>
      (show framableF okF R (.guard _) from .guard _ (IH _ (hk (dec e a))))
  | br c k hg hk => exact .br c _ (fun x => guards_to_step_guard _
      (guards_to_step_interpWith h dec _ (hg x))) fun x => guarded (IH _ (hk x))

theorem guards_to_step_lift (t : CTree.{u,v} E B X) (ht : guards_to_step t) :
    guards_to_step (CTree.lift.{u,v,w} t) := by
  induction ht with
  | step t q ho => exact .step _ (CTree.lift q) (by rw [observe_lift, ho]; rfl)
  | guard t q ho _ ih => exact .guard _ (CTree.lift q) (by rw [observe_lift, ho]; rfl) ih

theorem framable_lift (okE : E.I → Prop) : ∀ t : CTree.{u,v} E B X,
    Framable okE t → Framable okE (CTree.lift.{u,v,w} t) := by
  coinduction R _ IH
  intro t ht
  show framableF okE R (CTree.lift t).observe
  rw [observe_lift]
  have ht := (framable_unfold okE t).1 ht
  generalize t.observe = o at ht ⊢
  cases ht with
  | ret x => exact .ret _
  | stuck => exact .stuck
  | step q hq => exact .step _ (IH _ hq)
  | guard q hq => exact .guard _ (IH _ hq)
  | vis e k he hk => exact .vis e _ he fun x => IH _ (hk x)
  | br c k hg hk => exact .br c _ (fun x => guards_to_step_lift _ (hg x)) fun x => IH _ (hk x)

variable (h : (e : E.I) → CTree.{u,0} F B (E.O e))

/-- Interpretation preserves finite guarded-step prefixes. -/
theorem guards_to_step_interp {X : Type u} (t : CTree.{u,0} E B X) (ht : guards_to_step t) :
    guards_to_step (interp h t) := guards_to_step_interpWith h (fun _ => id) t ht

theorem guards_to_step_interpL (t : CTree.{u,v} E B X) (ht : guards_to_step t) :
    guards_to_step (interpL h t) :=
  guards_to_step_interpWith (fun e => CTree.lift (h e)) (fun _ => ULift.down) t ht

/-- Framability survives interpretation with framable handler responses. -/
theorem framable_interp {X : Type u} (okE : E.I → Prop) (okF : F.I → Prop)
    (Hh : ∀ e, okE e → Framable okF (h e)) (t : CTree.{u,0} E B X) (ht : Framable okE t) :
    Framable okF (interp h t) := framable_interpWith h (fun _ => id) okE okF Hh t ht

theorem framable_interpL (okE : E.I → Prop) (okF : F.I → Prop)
    (Hh : ∀ e, okE e → Framable okF (h e)) (t : CTree.{u,v} E B X) (ht : Framable okE t) :
    Framable okF (interpL h t) := framable_interpWith (fun e => CTree.lift (h e))
      (fun _ => ULift.down) okE okF (fun e he => framable_lift _ _ (Hh e he)) t ht

end InterpFramable

/-- Erasing thread yield/fork events preserves framability. -/
theorem framable_thread {E B : Effect.{0}} {X : Type} (okE : E.I → Prop)
    (t : CTree.{0,0} (yieldE ⊕ₑ forkE ⊕ₑ E) B X) (ht : Framable (okE_thread okE) t) :
    Framable okE (interp_thread t) := by
  refine framable_interp handle_yield (okE_lift okE) okE ?_ _
    (framable_interp handle_thread (okE_thread okE) (okE_lift okE) ?_ t ht)
  · rintro (_ | m) he
    · exact fr_ret okE _
    · exact fr_vis okE m pure he fun x => fr_ret okE x
  · rintro (y | _ | m) he
    · show Framable _ (CTree.vis _ _); exact fr_vis _ _ _ trivial fun x => fr_ret _ x
    · exact fr_ret _ _
    · show Framable _ (CTree.vis _ _); exact fr_vis _ _ _ he fun x => fr_ret _ x

section PoolFramable
variable {E B : Effect.{0}} (okE : E.I → Prop)

/-- Every thread in the pool is framable. -/
def pool_framable {n : Nat} (v : Pool E B n) : Prop :=
  ∀ i : Fin n, Framable (okE_thread okE) v[i]

/-- Replacing a slot with a framable thread preserves pool framability. -/
theorem pool_framable_replace {n} (v : Pool E B n) (i : Fin n) (t : Thread E B)
    (hv : pool_framable okE v) (ht : Framable (okE_thread okE) t) :
    pool_framable okE (v.set i t) :=
  vector_replace_pointwise (fun a _ : Thread E B => Framable (okE_thread okE) a) v v i t t
    (fun j _ => hv j) ht

/-- Removing a slot preserves pool framability. -/
theorem pool_framable_remove {n} (v : Pool E B (n + 1)) (i : Fin (n + 1))
    (hv : pool_framable okE v) : pool_framable okE (v.eraseIdx i) :=
  vector_remove_pointwise (fun a _ : Thread E B => Framable (okE_thread okE) a) v v i
    (fun j _ => hv j)

/-- Prepending a framable thread preserves pool framability. -/
theorem pool_framable_cons {n} (t : Thread E B) (v : Pool E B n)
    (ht : Framable (okE_thread okE) t) (hv : pool_framable okE v) :
    pool_framable okE (Vector.cons t v) :=
  vector_cons_pointwise (fun a _ : Thread E B => Framable (okE_thread okE) a) t t v v ht hv

private theorem observe_project_head {t : Completed E B}
    {o : CTreeF.{0,1,_} (E ⊕ₑ schedE) B PUnit.{2} (Completed E B)} (ho : t.observe = o) :
    (project_scheduled t).observe = (project_scheduled o.toTree).observe :=
  project_scheduled_observe_eq (ho.trans (observe_toTree o).symm)

/-- Every policy preserves framability after projecting selections to steps. -/
theorem framable_schedule [Bn -< B] (sch : Scheduler) (n : Nat) (ts : Pool E B n)
    (focus : Option (Fin n)) (st : sch.sched_state) (hbf : pool_branchfree ts)
    (hfr : pool_framable okE ts) :
    Framable okE (project_scheduled (schedule_policy sch n ts focus st)) := by
  revert n ts focus st hbf hfr
  coinduction R hR ih
  intro n ts focus st hbf hfr
  have guard_R : ∀ x, R x → R (.guard x) := fun x hx => b_chain hR _
    (show framableF okE R (CTree.guard _).observe by rw [observe_guard]; exact .guard _ hx)
  have sched_R : ∀ j (k : PUnit → Completed E B), R (project_scheduled (k ⟨⟩)) →
      R (project_scheduled (.vis (.inr j) k)) := fun j k hk => by
    rw [project_scheduled_scheduled]
    step
    exact (show framableF okE R (CTree.step _).observe by
      rw [observe_step]; exact .step _ (guard_R _ hk))
  have sched_gts : ∀ j (k : PUnit → Completed E B),
      guards_to_step (project_scheduled (.vis (.inr j) k)) := fun j k =>
    .step _ _ (by rw [project_scheduled_scheduled, observe_step])
  show framableF okE R (project_scheduled (schedule_policy sch n ts focus st)).observe
  rcases focus with _ | i
  · cases n with
    | zero =>
      rw [observe_project_head (schedule_policy_empty_none sch ts st)]
      exact (show framableF okE R (project_scheduled (pure ⟨⟩ : CTree.{0,1} _ B PUnit.{2})).observe by
        rw [project_scheduled_ret, observe_pure]; exact .ret _)
    | succ n =>
      rw [project_scheduled_observe_eq (observe_schedule_policy sch (n+1) ts none st)]
      generalize sch.sched_pick n st = pick
      generalize sch.sched_arity n st = a at pick
      cases a with
      | zero =>
        show framableF okE R (project_scheduled (.vis (.inr _) fun _ => _)).observe
        rw [project_scheduled_scheduled, observe_step]
        exact .step _ (guard_R _ (guard_R _ (ih _ ts (some (pick 0).1) (pick 0).2 hbf hfr)))
      | succ a =>
        show framableF okE R (project_scheduled (CTree.br _ fun x => _)).observe
        rw [project_scheduled_br, observe_br]
        refine .br _ _ (fun y => guards_to_step_guard _ (sched_gts _ _)) fun y => ?_
        let j := ((Event.Subeffect.map (E₁ := Bn) (E₂ := B) (⟨a+2⟩ : Bn.I)).2 y).down
        exact guard_R _ (sched_R _ _ (guard_R _ (ih _ ts (some (pick j).1) (pick j).2 hbf hfr)))
  · cases n with
    | zero => exact i.elim0
    | succ n =>
      have Hi := (branchfree_unfold _).1 (hbf i)
      have Hfi := (framable_unfold _ _).1 (hfr i)
      generalize hobs : ts[i].observe = ot at Hi Hfi
      cases Hi with
      | ret x =>
        rw [observe_project_head (schedule_policy_focused_ret sch n ts i st hobs)]
        simp only [CTreeF.toTree, project_scheduled_guard, observe_guard]
        exact .guard _ (ih _ _ _ _ (pool_branchfree_remove _ i hbf)
          (pool_framable_remove okE _ i hfr))
      | stuck =>
        rw [observe_project_head (schedule_policy_focused_stuck sch n ts i st hobs)]
        simp only [CTreeF.toTree, project_scheduled_stuck, observe_stuck]
        exact .stuck
      | step t ht =>
        cases Hfi with
        | step _ hft =>
          rw [observe_project_head (schedule_policy_focused_step sch n ts i t st hobs)]
          simp only [CTreeF.toTree, project_scheduled_step, project_scheduled_guard, observe_step]
          exact .step _ (guard_R _ (guard_R _ (ih _ _ _ _ (pool_branchfree_replace _ i t hbf ht)
            (pool_framable_replace okE _ i t hfr hft))))
      | guard t ht =>
        cases Hfi with
        | guard _ hft =>
          rw [observe_project_head (schedule_policy_focused_guard sch n ts i t st hobs)]
          simp only [CTreeF.toTree, project_scheduled_guard, observe_guard]
          exact .guard _ (ih _ _ _ _ (pool_branchfree_replace _ i t hbf ht)
            (pool_framable_replace okE _ i t hfr hft))
      | vis e k hk =>
        cases Hfi with
        | vis _ _ he hfk =>
          rcases e with ⟨⟩ | ⟨⟩ | e
          · rw [observe_project_head (schedule_policy_focused_yield sch n ts i k st hobs)]
            simp only [CTreeF.toTree, project_scheduled_guard, observe_guard]
            exact .guard _ (ih _ _ _ _ (pool_branchfree_replace _ i _ hbf (hk _))
              (pool_framable_replace okE _ i _ hfr (hfk _)))
          · rw [observe_project_head (schedule_policy_focused_fork sch n ts i k st hobs)]
            simp only [CTreeF.toTree, project_scheduled_guard, observe_guard]
            exact .guard _ (ih _ _ _ _
              (pool_branchfree_cons _ _ (hk true) (pool_branchfree_replace _ i _ hbf (hk false)))
              (pool_framable_cons okE _ _ (hfk true)
                (pool_framable_replace okE _ i _ hfr (hfk false))))
          · rw [observe_project_head (schedule_policy_focused_user_event sch n ts i e k st hobs)]
            simp only [CTreeF.toTree, project_scheduled_user, project_scheduled_guard, observe_vis]
            exact .vis e _ he fun x => guard_R _ (guard_R _ (ih _ _ _ _
              (pool_branchfree_replace _ i _ hbf (hk x))
              (pool_framable_replace okE _ i _ hfr (hfk x))))

end PoolFramable

/-- Deterministic round robin adds admissible selections and preserves source nodes. -/
theorem framable_schedule_rr {E : Effect.{0}} (okE : E.I → Prop) (n : Nat) (ts : Pool E Bn n)
    (focus : Option (Fin n)) (cursor : Nat) (hbf : pool_branchfree ts)
    (hfr : pool_framable okE ts) :
    Framable (okE_policy okE) (schedule_policy rr_scheduler n ts focus cursor) := by
  -- `schedule_rr` keeps the cursor at type `Nat` (`rr_scheduler.sched_state` does not reduce
  -- under `rw`).
  show Framable _ (schedule_rr n ts focus cursor)
  revert n ts focus cursor hbf hfr
  coinduction R hR ih
  intro n ts focus cursor hbf hfr
  have guarded {q} (hq : R q) : R (.guard q) := b_chain hR _ (.guard _ hq : framableF _ R _)
  show framableF (okE_policy okE) R (schedule_rr n ts focus cursor).observe
  rcases focus with _ | i
  · cases n with
    | zero => rw [schedule_rr_empty_none]; exact .ret _
    | succ n =>
      rw [schedule_rr_no_focus_nonempty]
      exact .vis _ _ trivial fun _ => guarded (ih _ _ _ _ hbf hfr)
  · cases n with
    | zero => exact i.elim0
    | succ n =>
      have Hi := (branchfree_unfold _).1 (hbf i)
      have Hfi := (framable_unfold _ _).1 (hfr i)
      generalize hobs : ts[i].observe = ot at Hi Hfi
      cases Hi with
      | ret x =>
        rw [schedule_rr_focused_ret n ts i cursor hobs]
        exact .guard _ (ih _ _ _ _ (pool_branchfree_remove _ i hbf)
          (pool_framable_remove okE _ i hfr))
      | stuck =>
        rw [schedule_rr_focused_stuck n ts i cursor hobs]; exact .stuck
      | step t ht =>
        cases Hfi with
        | step _ hft =>
          rw [schedule_rr_focused_step n ts i t cursor hobs]
          exact .step _ (guarded (ih _ _ _ _ (pool_branchfree_replace _ i t hbf ht)
            (pool_framable_replace okE _ i t hfr hft)))
      | guard t ht =>
        cases Hfi with
        | guard _ hft =>
          rw [schedule_rr_focused_guard n ts i t cursor hobs]
          exact .guard _ (ih _ _ _ _ (pool_branchfree_replace _ i t hbf ht)
            (pool_framable_replace okE _ i t hfr hft))
      | vis e k hk =>
        cases Hfi with
        | vis _ _ he hfk =>
          rcases e with ⟨⟩ | ⟨⟩ | e
          · rw [schedule_rr_focused_yield n ts i k cursor hobs]
            exact .guard _ (ih _ _ _ _ (pool_branchfree_replace _ i _ hbf (hk _))
              (pool_framable_replace okE _ i _ hfr (hfk _)))
          · rw [schedule_rr_focused_fork n ts i k cursor hobs]
            exact .guard _ (ih _ _ _ _
              (pool_branchfree_cons _ _ (hk true) (pool_branchfree_replace _ i _ hbf (hk false)))
              (pool_framable_cons okE _ _ (hfk true)
                (pool_framable_replace okE _ i _ hfr (hfk false))))
          · rw [schedule_rr_focused_user_event n ts i e k cursor hobs]
            exact .vis _ _ he fun x => guarded (ih _ _ _ _ (pool_branchfree_replace _ i _ hbf (hk x))
              (pool_framable_replace okE _ i _ hfr (hfk x)))

section TranslateFramable
variable {E F B : Effect.{u}} {X : Type (max u v)}

/-- Translation preserves finite guarded-step prefixes. -/
theorem guards_to_step_translate (f : (e : E.I) → (f : F.I) × (F.O f → E.O e)) (t : CTree.{u,v} E B X)
    (ht : guards_to_step t) : guards_to_step (translate f t) := by
  induction ht with
  | step t u H => exact .step _ (translate f u) (by rw [observe_translate, H])
  | guard t u H _ ih =>
    exact .guard _ (translate f u) (by rw [observe_translate, H]) ih

/-- One framable node of `translate f t` from one of `t`, if `f` maps admissible events to
admissible events (shared body of the two `framable_translate_*` theorems). -/
private theorem framable_translate (f : (e : E.I) → (f : F.I) × (F.O f → E.O e))
    (okE : E.I → Prop) (okF : F.I → Prop) (hf : ∀ e, okE e → okF (f e).1) :
    ∀ t : CTree.{u,v} E B X, Framable okE t → Framable okF (translate f t) := by
  coinduction R _ IH
  intro t ht
  show framableF okF R (translate f t).observe
  have Ht := (framable_unfold okE t).1 ht
  rw [observe_translate]
  generalize t.observe = o at Ht ⊢
  cases Ht with
  | ret x => exact .ret x
  | stuck => exact .stuck
  | step q hq => exact .step _ (IH _ hq)
  | guard q hq => exact .guard _ (IH _ hq)
  | vis e k he hk => exact .vis _ _ (hf e he) fun x => IH _ (hk _)
  | br c k hg hk => exact .br c _ (fun y => guards_to_step_translate f _ (hg y)) fun y => IH _ (hk y)

/-- Embedding a tree's events under a right summand preserves framability. -/
theorem framable_translate_inr1 (okE : E.I → Prop) (t : CTree.{u,v} E B X) (ht : Framable okE t) :
    Framable (okE_lift (F := F) okE)
      (translate (fun e => (⟨.inr e, id⟩ : (f : (F ⊕ₑ E).I) × ((F ⊕ₑ E).O f → E.O e))) t) :=
  framable_translate _ okE _ (fun _ he => he) t ht

end TranslateFramable

/-- Embedding source events under the policy's left summand frames. -/
theorem framable_translate_inl1 {E B : Effect.{0}} {X : Type v} (okE : E.I → Prop)
    (t : CTree.{0,v} E B X) (ht : Framable okE t) :
    Framable (okE_policy okE)
      (translate (fun e => (⟨.inl e, id⟩ : (f : (E ⊕ₑ schedE).I) × ((E ⊕ₑ schedE).O f → E.O e)))
        t) :=
  framable_translate _ okE _ (fun _ he => he) t ht

/-- Nondeterministic scheduler erasure preserves framability. -/
theorem framable_erased_nd {E B : Effect.{0}} [Bn -< B] (okE : E.I → Prop) (n : Nat)
    (ts : Pool E B n) (focus : Option (Fin n)) (hbf : pool_branchfree ts)
    (hfr : pool_framable okE ts) : Framable okE (project_scheduled (schedule n ts focus)) :=
  framable_schedule okE nd_scheduler n ts focus ⟨⟩ hbf hfr

/-- Round-robin scheduler erasure preserves framability. -/
theorem framable_erased_rr {E : Effect.{0}} (okE : E.I → Prop) (n : Nat) (ts : Pool E Bn n)
    (focus : Option (Fin n)) (cursor : Nat) (hbf : pool_branchfree ts)
    (hfr : pool_framable okE ts) :
    Framable okE (project_scheduled (schedule_rr n ts focus cursor)) :=
  framable_schedule okE rr_scheduler n ts focus cursor hbf hfr

-- Not ported: `framable_handler` (Ltac; the handler obligations of `framable_thread` are proved
-- inline). `framable_translate` is a private shared body of `framable_translate_inr1/inl1`.

end Tisl.Yield
