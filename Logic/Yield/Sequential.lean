/- SPDX-License-Identifier: MIT -/
module

public import Logic.Yield.RoundRobin
public import Logic.Yield.Nondeterministic
public import Logic.CTree.Sim

/-!
# Sequential thread segments and the cooperative prefix equation

A `Sequential` raw thread has no yield, fork or hidden branch anywhere: only returns, `stuck`,
guards, visible steps and user events. A focused pool slot whose head segment is sequential runs
in the scheduled pool exactly as its standalone erased run (`interp_thread`), then rejoins the
pool with the residual continuation, for every scheduler (← `CTree/Interp/Yield/Sequential.v`).
-/

@[expose] public section
namespace Tisl.Yield
open CTree CTree.FixedPoint
open Event (Effect)

/-! ## Sequential threads -/

section SequentialThreads
variable {E B : Effect.{0}} {X : Type}

/-- Only user events: yields and forks are rejected. -/
def user_only : (yieldE ⊕ₑ forkE ⊕ₑ E).I → Prop
  | .inr (.inr _) => True
  | _ => False

/-- A sequential raw thread is branch-free and has no yield/fork events; reuses the existing
coinductive predicates instead of a third tower. -/
def Sequential (t : CTree.{0,0} (yieldE ⊕ₑ forkE ⊕ₑ E) B X) : Prop :=
  BranchFree t ∧ Framable user_only t

/-- Node shapes of a sequential thread, for inversion only (Rocq `sequentialF`). -/
inductive SequentialF (R : CTree.{0,0} (yieldE ⊕ₑ forkE ⊕ₑ E) B X → Prop) :
    CTreeF.{0,0,_} (yieldE ⊕ₑ forkE ⊕ₑ E) B X (CTree (yieldE ⊕ₑ forkE ⊕ₑ E) B X) → Prop
  | ret (x : X) : SequentialF R (.ret x)
  | stuck : SequentialF R .stuck
  | guard (t : CTree (yieldE ⊕ₑ forkE ⊕ₑ E) B X) : R t → SequentialF R (.guard t)
  | step (t : CTree (yieldE ⊕ₑ forkE ⊕ₑ E) B X) : R t → SequentialF R (.step t)
  | vis (e : E.I) (k : E.O e → CTree (yieldE ⊕ₑ forkE ⊕ₑ E) B X) :
      (∀ y, R (k y)) → SequentialF R (.vis (.inr (.inr e)) k)

/-- Expose the node of a branch-free, user-only thread. -/
theorem sequential_inv (t : CTree (yieldE ⊕ₑ forkE ⊕ₑ E) B X) (h : Sequential t) :
    SequentialF Sequential t.observe := by
  obtain ⟨hb, hf⟩ := h
  rw [branchfree_unfold] at hb
  rw [framable_unfold] at hf
  generalize t.observe = ot at hb hf ⊢
  cases hb with
  | ret x => exact .ret x
  | stuck => exact .stuck
  | step t hb => cases hf with | step _ hf => exact .step t ⟨hb, hf⟩
  | guard t hb => cases hf with | guard _ hf => exact .guard t ⟨hb, hf⟩
  | vis e k hb =>
    cases hf with
    | vis _ _ hok hf =>
      rcases e with _ | _ | e
      · exact (hok : False).elim
      · exact (hok : False).elim
      · exact .vis e k fun y => ⟨hb y, hf y⟩

end SequentialThreads

/-! ## Erasure of a standalone thread, node by node (`interp_thread`) -/

section ThreadNodes
variable {E B : Effect.{0}} {X : Type}

/-- Standalone erasure of a stuck thread is stuck. -/
theorem interp_thread_stuck_node :
    interp_thread (.stuck : CTree (yieldE ⊕ₑ forkE ⊕ₑ E) B X) = .stuck := by
  simp [interp_thread, interp_yield]

/-- Standalone erasure commutes with a leading guard. -/
theorem interp_thread_guard_node (t : CTree (yieldE ⊕ₑ forkE ⊕ₑ E) B X) :
    interp_thread (.guard t) = .guard (interp_thread t) := by
  simp [interp_thread, interp_yield]

/-- Standalone erasure turns a visible step into a step followed by two guards. -/
theorem interp_thread_step_node (t : CTree (yieldE ⊕ₑ forkE ⊕ₑ E) B X) :
    interp_thread (.step t) = .step (.guard (.guard (interp_thread t))) := by
  simp [interp_thread, interp_yield]

end ThreadNodes

/-! ## Guard alignment closed under a shared bind prefix

`AlignRel Base` relates `Base` pairs under any number of leading guards, identical trees, and any
pair with the same prefix `h` whose continuations are themselves related. It is a `galigned`
post-fixpoint whenever every `Base` pair aligns, hence is contained in `~`. -/

section AlignBind
variable {F B : Effect.{u}} {X : Type (max u v)}
  (Base : CTree.{u,v} F B X → CTree.{u,v} F B X → Prop)

/-- Close a base relation under leading guards, equality, and shared bind prefixes with related
continuations: exactly one scheduler turn (Rocq `align_rel`). -/
inductive AlignRel : CTree.{u,v} F B X → CTree.{u,v} F B X → Prop
  | at (a b : Nat) (t u T U : CTree F B X) :
      Base t u → T ≅ guards a t → U ≅ guards b u → AlignRel T U
  | equ (T U : CTree F B X) : T ≅ U → AlignRel T U
  | bind (a b : Nat) {Z : Type (max u v)} (h : CTree F B Z) (f g : Z → CTree F B X)
      (T U : CTree F B X) : (∀ z, AlignRel (f z) (g z)) →
      T ≅ guards a (h >>= fun z => .guard (f z)) →
      U ≅ guards b (h >>= fun z => .guard (g z)) → AlignRel T U

/-- Equal trees have aligned nodes. -/
theorem align_equ_step (T U : CTree F B X) (H : T ≅ U) : GalignF (AlignRel Base) T U := by
  have L := equ_toTree T
  have R := equ_trans (equ_symm H) L
  generalize T.observe = o at L R
  cases o with
  | ret r => exact .ret 0 0 r L R
  | stuck => exact .stuck 0 0 L R
  | step t => exact .step 0 0 t t L R (.equ t t (equ_refl _))
  | guard t => exact .guard 0 0 t t L R (.equ t t (equ_refl _))
  | vis e k => exact .vis 0 0 e k k L R fun _ => .equ _ _ (equ_refl _)
  | br c k => exact .br 0 0 c k k L R fun _ => .equ _ _ (equ_refl _)

/-- A common bind prefix with related continuations has aligned nodes. -/
theorem align_bind_step (a b : Nat) {Z : Type (max u v)} (h : CTree F B Z) (f g : Z → CTree F B X)
    (T U : CTree F B X) (Hfg : ∀ z, AlignRel Base (f z) (g z))
    (ET : T ≅ guards a (h >>= fun z => .guard (f z)))
    (EU : U ≅ guards b (h >>= fun z => .guard (g z))) : GalignF (AlignRel Base) T U := by
  have head (k : Z → CTree F B X) : (h >>= k) ≅ h.observe.toTree >>= k :=
    equ_of_observe_eq (by simp only [observe_bind, observe_toTree])
  have L := equ_trans ET (guards_equ a _ _ (head _))
  have R := equ_trans EU (guards_equ b _ _ (head _))
  generalize h.observe = o at L R
  cases o with
  | ret z =>
    exact .guard a b _ _ (by rw [← guards_guard]; exact L)
      (by rw [← guards_guard]; exact R) (Hfg z)
  | stuck => exact .stuck a b L R
  | step s =>
    exact .step a b _ _ L R (.bind 0 0 s f g _ _ Hfg (equ_refl _) (equ_refl _))
  | guard t =>
    exact .guard a b _ _ (by rw [← guards_guard]; exact L) (by rw [← guards_guard]; exact R)
      (.bind 0 0 t f g _ _ Hfg (equ_refl _) (equ_refl _))
  | vis e k =>
    exact .vis a b e _ _ L R fun x => .bind 0 0 (k x) f g _ _ Hfg (equ_refl _) (equ_refl _)
  | br c k =>
    exact .br a b c _ _ L R fun x => .bind 0 0 (k x) f g _ _ Hfg (equ_refl _) (equ_refl _)

/-- Leading finite guard prefixes preserve node alignment. -/
theorem galignF_guards (a b : Nat) (t u T U : CTree F B X) (H : GalignF (AlignRel Base) t u)
    (ET : T ≅ guards a t) (EU : U ≅ guards b u) : GalignF (AlignRel Base) T U := by
  have add {x y z : CTree F B X} {p q} (hx : x ≅ guards p y) (hy : y ≅ guards q z) :
      x ≅ guards (p + q) z := by
    rw [guards_add]; exact equ_trans hx (guards_equ p _ _ hy)
  cases H with
  | guard n m t' u' El Er H =>
    exact .guard (a+n) (b+m) t' u' (add (p := a) ET El) (add (p := b) EU Er) H
  | ret n m r El Er => exact .ret (a+n) (b+m) r (add ET El) (add EU Er)
  | br n m c k k' El Er H => exact .br (a+n) (b+m) c k k' (add ET El) (add EU Er) H
  | vis n m e k k' El Er H => exact .vis (a+n) (b+m) e k k' (add ET El) (add EU Er) H
  | stuck n m El Er => exact .stuck (a+n) (b+m) (add ET El) (add EU Er)
  | step n m t' u' El Er H => exact .step (a+n) (b+m) t' u' (add ET El) (add EU Er) H

/-- The alignment closure is a post-fixpoint when every base pair aligns. -/
theorem align_rel_step (Hbase : ∀ t u, Base t u → GalignF (AlignRel Base) t u) (T U : CTree F B X)
    (H : AlignRel Base T U) : GalignF (AlignRel Base) T U := by
  cases H with
  | «at» a b t u T U Hb ET EU => exact galignF_guards Base a b t u T U (Hbase t u Hb) ET EU
  | equ T U H => exact align_equ_step Base T U H
  | bind a b h f g T U Hfg ET EU => exact align_bind_step Base a b h f g T U Hfg ET EU

end AlignBind

/-! ## The cooperative prefix equation, generically over the scheduling policy

A focused sequential segment preserves the policy state until it rejoins the pool; the scheduled
observations are projected to silent steps. -/

section Prefix
variable {E F B : Effect.{0}} [Bn -< B] {Sg : Type}
  (handler : (e : E.I) → StateT Sg (CTree.{0,0} F B) (E.O e))
  (sch : Scheduler) (st : sch.sched_state) (n : Nat) (ts : Pool E B (n + 1)) (i : Fin (n + 1))
  {Y : Type} (K : Y → Thread E B)

-- Run the focused pool under the direct scheduling policy (Rocq section-local `run`).
set_option hygiene false in
local notation:max "run " us:max σ:max =>
  interp_stateL handler (project_scheduled (schedule_policy sch (n + 1) us (some i) st)) σ

/-- Exact congruence for one focused node. -/
theorem run_slot_equ (t t' : Thread E B) (σ : Sg) (H : t = t') :
    run (ts.set i t) σ = run (ts.set i t') σ := by
  rw [H]

private theorem run_head (us : Pool E B (n+1)) (σ : Sg)
    {o : CTreeF.{0,1,_} (E ⊕ₑ schedE) B PUnit.{2} (Completed E B)}
    (ho : (schedule_policy sch (n+1) us (some i) st).observe = o) :
    (run us σ).observe = (interp_stateL handler (project_scheduled o.toTree) σ).observe :=
  interp_stateL_observe_eq handler (project_scheduled_observe_eq (ho.trans (observe_toTree o).symm)) σ

/-- Exact equation for a focused stuck node. -/
theorem run_slot_stuck (t : Thread E B) (σ : Sg) (H : t = .stuck) :
    run (ts.set i t) σ ≅ .stuck := by
  apply equ_of_observe_eq
  exact run_head handler sch st n i _ σ (schedule_policy_focused_stuck sch n _ i st (by simp [H]))

/-- Exact equation for a focused guard. -/
theorem run_slot_guard (t : Thread E B) (σ : Sg) :
    run (ts.set i (.guard t)) σ ≅ .guard (run (ts.set i t) σ) := by
  apply equ_of_observe_eq
  have h := run_head handler sch st n i (ts.set i (.guard t)) σ
    (schedule_policy_focused_guard sch n _ i t st (by simp))
  rw [Vector.set_set] at h
  exact h

/-- Exact equation for a focused step. -/
theorem run_slot_step (t : Thread E B) (σ : Sg) :
    run (ts.set i (.step t)) σ ≅ .step (guards 3 (run (ts.set i t) σ)) := by
  apply equ_of_observe_eq
  have h := run_head handler sch st n i (ts.set i (.step t)) σ
    (schedule_policy_focused_step sch n _ i t st (by simp))
  rw [Vector.set_set] at h
  exact h

/-- Exact equation for a focused user event. -/
theorem run_slot_user (e : E.I) (k : E.O e → Thread E B) (σ : Sg) :
    run (ts.set i (.vis (.inr (.inr e)) k)) σ ≅
      (CTree.lift (handler e σ) >>= fun p => guards 3 (run (ts.set i (k p.down.1)) p.down.2)) := by
  apply equ_of_observe_eq
  have h := run_head handler sch st n i (ts.set i (.vis (.inr (.inr e)) k)) σ
    (schedule_policy_focused_user_event sch n _ i e k st (by simp))
  simp only [Vector.set_set] at h
  exact h

/-- Scheduled sequential segment versus its standalone erased run followed by rejoin
(Rocq `prefix_base`). -/
inductive PrefixBase : CTree.{0,1} F B (PUnit.{2} × Sg) → CTree.{0,1} F B (PUnit.{2} × Sg) → Prop
  | at (w : CTree (yieldE ⊕ₑ forkE ⊕ₑ E) B Y) (σ : Sg) :
      Sequential w →
      PrefixBase (run (ts.set i (w >>= K)) σ)
        (CTree.lift (interp_state handler (interp_thread w) σ) >>= fun p =>
          run (ts.set i (K p.down.1)) p.down.2)

/-- One node of a sequential segment aligns the scheduled and standalone runs. -/
theorem prefix_base_step (t u : CTree.{0,1} F B (PUnit.{2} × Sg))
    (H : PrefixBase handler sch st n ts i K t u) :
    GalignF (AlignRel (PrefixBase handler sch st n ts i K)) t u := by
  obtain ⟨w, σ, hw⟩ := H
  have hs := sequential_inv w hw
  have ho : (w >>= K).observe = (w.observe.toTree >>= K).observe := by
    simp only [observe_bind, observe_toTree]
  refine galignF_guards _ 0 0 (run (ts.set i (w.observe.toTree >>= K)) σ)
    (CTree.lift (interp_state handler (interp_thread w.observe.toTree) σ) >>= fun p =>
      run (ts.set i (K p.down.1)) p.down.2) _ _ ?_
    (equ_of_observe_eq (interp_stateL_observe_eq handler (project_scheduled_observe_eq
      (schedule_policy_focus_set_observe_eq sch n ts i st ho)) σ))
    (bind_equ (lift_equ (interp_state_equ handler
      (interp_equ handle_yield (interp_equ handle_thread (equ_toTree w))) σ)) (fun _ => equ_refl _))
  generalize w.observe = o at hs ⊢
  cases hs with
  | ret y =>
    apply align_equ_step
    exact equ_refl _
  | stuck =>
    exact .stuck 0 0 (run_slot_stuck handler sch st n ts i _ σ rfl) (equ_refl _)
  | guard w' hw' =>
    exact .guard 0 0 _ _ (run_slot_guard handler sch st n ts i _ σ) (equ_refl _)
      (.at 0 0 _ _ _ _ (.at w' σ hw') (equ_refl _) (equ_refl _))
  | step w' hw' =>
    exact .step 0 0 _ _ (run_slot_step handler sch st n ts i _ σ) (equ_refl _)
      (.at 3 3 _ _ _ _ (.at w' σ hw') (equ_refl _) (equ_refl _))
  | vis e k hk =>
    refine align_bind_step _ 0 0 (CTree.lift (handler e σ))
      (fun p => guards 2 (run (ts.set i (k p.down.1 >>= K)) p.down.2))
      (fun p => guards 2 (CTree.lift (interp_state handler (interp_thread (k p.down.1)) p.down.2)
        >>= fun q => run (ts.set i (K q.down.1)) q.down.2)) _ _
      (fun p => .at 2 2 _ _ _ _ (.at (k p.down.1) p.down.2 (hk _)) (equ_refl _) (equ_refl _))
      (run_slot_user handler sch st n ts i e _ σ) ?_
    simp only [CTreeF.toTree, interp_thread_user_node, interp_state_vis, lift_bind,
      CTree.bind_assoc, interp_state_guard, lift_guard, guard_bind, guards_zero]
    exact equ_refl _

/-- A focused sequential segment runs standalone and then rejoins its pool. -/
theorem run_prefix_bind (w : CTree (yieldE ⊕ₑ forkE ⊕ₑ E) B Y) (σ : Sg) (hw : Sequential w) :
    run (ts.set i (w >>= K)) σ ~
      (CTree.lift (interp_state handler (interp_thread w) σ) >>= fun p =>
        run (ts.set i (K p.down.1)) p.down.2) :=
  galigned_sbisim _ _ <| galigned_coind (AlignRel (PrefixBase handler sch st n ts i K))
    (align_rel_step _ (prefix_base_step handler sch st n ts i K)) _ _
    (.at 0 0 _ _ _ _ (.at w σ hw) (equ_refl _) (equ_refl _))

end Prefix

/-! ## The prefix equation for the instrumented policy runner

A focused sequential interval never invokes the policy. Its observations are only relabelled user
logs, with the same actual pool continuation. -/

section FairPrefix
variable {E : Effect.{0}} {W Sg X : Type} (sch : Scheduler)
  (handler : (e : E.I) → StateT Sg (ctreeW.{0,0} W Bn) (E.O e))
  (st : sch.sched_state) (n : Nat) (ts : Pool E Bn (n + 1)) (i : Fin (n + 1))
  (K : X → Thread E Bn)

set_option hygiene false in
local notation:max "run " us:max σ:max => interp_schedule_fair sch handler (n + 1) us (some i) st σ

theorem fair_prefix_slot_equ (t u : Thread E Bn) (σ : Sg) (H : t = u) :
    run (ts.set i t) σ = run (ts.set i u) σ := by
  rw [H]

theorem fair_prefix_slot_guard (t : Thread E Bn) (σ : Sg) :
    run (ts.set i (.guard t)) σ ≅ .guard (run (ts.set i t) σ) := by
  have h := interp_schedule_fair_guard_exact sch handler n (ts.set i (.guard t)) i t st σ (by simp)
  rwa [Vector.set_set] at h

theorem fair_prefix_slot_step (t : Thread E Bn) (σ : Sg) :
    run (ts.set i (.step t)) σ ≅ .step (guards 2 (run (ts.set i t) σ)) := by
  have h := interp_schedule_fair_step_exact sch handler n (ts.set i (.step t)) i t st σ (by simp)
  rwa [Vector.set_set] at h

theorem fair_prefix_slot_user (e : E.I) (k : E.O e → Thread E Bn) (σ : Sg) :
    run (ts.set i (.vis (.inr (.inr e)) k)) σ ≅
      (CTree.lift (translate relabel_log (handler e σ)) >>= fun p =>
        guards 2 (run (ts.set i (k p.down.1)) p.down.2)) := by
  have h := interp_schedule_fair_user_exact sch handler n (ts.set i (.vis (.inr (.inr e)) k))
    i e k st σ (by simp)
  simp only [Vector.set_set] at h
  exact h

/-- Scheduled sequential segment versus its relabelled standalone run followed by rejoin
(Rocq `fair_prefix_base`). -/
inductive FairPrefixBase :
    ctreeW.{0,1} (W ⊕ Nat) Bn (PUnit.{2} × Sg) → ctreeW.{0,1} (W ⊕ Nat) Bn (PUnit.{2} × Sg) → Prop
  | at (t : CTree (yieldE ⊕ₑ forkE ⊕ₑ E) Bn X) (σ : Sg) :
      Sequential t →
      FairPrefixBase (run (ts.set i (t >>= K)) σ)
        (CTree.lift (translate relabel_log (interp_state handler (interp_thread t) σ)) >>= fun p =>
          run (ts.set i (K p.down.1)) p.down.2)

theorem fair_prefix_base_step (T U : ctreeW.{0,1} (W ⊕ Nat) Bn (PUnit.{2} × Sg))
    (H : FairPrefixBase sch handler st n ts i K T U) :
    GalignF (AlignRel (FairPrefixBase sch handler st n ts i K)) T U := by
  obtain ⟨t, σ, ht⟩ := H
  have hs := sequential_inv t ht
  have ho : (t >>= K).observe = (t.observe.toTree >>= K).observe := by
    simp only [observe_bind, observe_toTree]
  refine galignF_guards _ 0 0 (run (ts.set i (t.observe.toTree >>= K)) σ)
    (CTree.lift (translate relabel_log (interp_state handler (interp_thread t.observe.toTree) σ))
      >>= fun p => run (ts.set i (K p.down.1)) p.down.2) _ _ ?_
    (by
      apply equ_of_observe_eq
      simp only [guards_zero, interp_schedule_fair]
      exact interp_stateL_observe_eq (policy_handler handler)
        (schedule_policy_focus_set_observe_eq sch n ts i st ho) σ)
    (bind_equ (lift_equ (translate_equ relabel_log (interp_state_equ handler
      (interp_equ handle_yield (interp_equ handle_thread (equ_toTree t))) σ))) (fun _ => equ_refl _))
  generalize t.observe = o at hs ⊢
  cases hs with
  | ret x =>
    apply align_equ_step
    exact equ_refl _
  | stuck =>
    exact .stuck 0 0 (interp_schedule_fair_stuck sch handler n (ts.set i .stuck) i st σ (by simp))
      (equ_refl _)
  | guard t' ht' =>
    exact .guard 0 0 _ _ (fair_prefix_slot_guard sch handler st n ts i (t' >>= K) σ) (equ_refl _)
      (.at 0 0 _ _ _ _ (.at t' σ ht') (equ_refl _) (equ_refl _))
  | step t' ht' =>
    exact .step 0 0 _ _ (fair_prefix_slot_step sch handler st n ts i (t' >>= K) σ) (equ_refl _)
      (.at 2 3 _ _ _ _ (.at t' σ ht') (equ_refl _) (equ_refl _))
  | vis e k hk =>
    refine align_bind_step _ 0 0 (CTree.lift (translate relabel_log (handler e σ)))
      (fun p => .guard (run (ts.set i (k p.down.1 >>= K)) p.down.2))
      (fun p => guards 2 (CTree.lift (translate relabel_log
        (interp_state handler (interp_thread (k p.down.1)) p.down.2)) >>= fun q =>
          run (ts.set i (K q.down.1)) q.down.2))
      _ _ (fun p => .at 1 2 _ _ _ _ (.at (k p.down.1) p.down.2 (hk _)) (equ_refl _) (equ_refl _))
      (fair_prefix_slot_user sch handler st n ts i e (fun x => k x >>= K) σ) ?_
    simp only [CTreeF.toTree, interp_thread_user_node, interp_state_vis, translate_bind,
      lift_bind, CTree.bind_assoc, interp_state_guard, translate_guard, lift_guard, guard_bind, guards_zero]
    exact equ_refl _

theorem fair_prefix_bind (t : CTree (yieldE ⊕ₑ forkE ⊕ₑ E) Bn X) (σ : Sg) (ht : Sequential t) :
    run (ts.set i (t >>= K)) σ ~
      (CTree.lift (translate relabel_log (interp_state handler (interp_thread t) σ)) >>= fun p =>
        run (ts.set i (K p.down.1)) p.down.2) :=
  galigned_sbisim _ _ <| galigned_coind (AlignRel (FairPrefixBase sch handler st n ts i K))
    (align_rel_step _ (fair_prefix_base_step sch handler st n ts i K)) _ _
    (.at 0 0 _ _ _ _ (.at t σ ht) (equ_refl _) (equ_refl _))

end FairPrefix

/-- Policy-generic join principle for a focused sequential segment. -/
theorem interp_schedule_fair_prefix_bind {E : Effect.{0}} {W Sg X : Type} (sch : Scheduler)
    (handler : (e : E.I) → StateT Sg (ctreeW W Bn) (E.O e)) (n : Nat) (ts : Pool E Bn (n + 1))
    (i : Fin (n + 1)) (t : CTree (yieldE ⊕ₑ forkE ⊕ₑ E) Bn X) (K : X → Thread E Bn)
    (st : sch.sched_state) (σ : Sg) (ht : Sequential t) :
    interp_schedule_fair sch handler (n + 1) (ts.set i (t >>= K)) (some i) st σ ~
      (CTree.lift (translate relabel_log (interp_state handler (interp_thread t) σ)) >>= fun p =>
        interp_schedule_fair sch handler (n + 1) (ts.set i (K p.down.1)) (some i) st p.down.2) :=
  fair_prefix_bind sch handler st n ts i K t σ ht

/-- Round-robin join principle for a focused sequential segment. -/
theorem interp_schedule_rr_prefix_bind {E : Effect.{0}} {W Sg : Type}
    (handler : (e : E.I) → StateT Sg (ctreeW W Bn) (E.O e)) (n : Nat) (ts : Pool E Bn (n + 1))
    (i : Fin (n + 1)) {Y : Type} (w : CTree (yieldE ⊕ₑ forkE ⊕ₑ E) Bn Y) (K : Y → Thread E Bn)
    (m : Nat) (σ : Sg) (hw : Sequential w) :
    interp_schedule_rr handler (n + 1) (ts.set i (w >>= K)) (some i) m σ ~
      (CTree.lift (translate relabel_log (interp_state handler (interp_thread w) σ)) >>= fun p =>
        interp_schedule_rr handler (n + 1) (ts.set i (K p.down.1)) (some i) m p.down.2) :=
  interp_schedule_fair_prefix_bind rr_scheduler handler n ts i w K m σ hw

/-- Nondeterministic join principle for a focused sequential segment. -/
theorem interp_schedule_nd_prefix_bind {E F B : Effect.{0}} [Bn -< B] {Sg : Type}
    (handler : (e : E.I) → StateT Sg (CTree F B) (E.O e)) (n : Nat) (ts : Pool E B (n + 1))
    (i : Fin (n + 1)) {Y : Type} (w : CTree (yieldE ⊕ₑ forkE ⊕ₑ E) B Y) (K : Y → Thread E B)
    (σ : Sg) (hw : Sequential w) :
    interp_schedule_nd handler (n + 1) (ts.set i (w >>= K)) (some i) σ ~
      (CTree.lift (interp_state handler (interp_thread w) σ) >>= fun p =>
        interp_schedule_nd handler (n + 1) (ts.set i (K p.down.1)) (some i) p.down.2) :=
  run_prefix_bind handler nd_scheduler ⟨⟩ n ts i K w σ hw

end Tisl.Yield

-- Not ported as declarations: the section-local `Let run` (Prefix) and `Local Notation run`
-- (FairPrefix) are `local notation`s; `Let rhs_k` is inlined as
-- `fun p => run (ts.set i (K p.1)) p.2`.
