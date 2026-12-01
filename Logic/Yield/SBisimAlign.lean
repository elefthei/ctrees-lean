/- SPDX-License-Identifier: MIT -/
module

public import Logic.Yield.SBisim
public import Logic.Interp.State
public import Logic.Yield.Policy
public import Logic.Yield.Nondeterministic

/-!
# Guard alignment of interpreters and schedulers

Pools up to finitely many leading guards (`pool_guard_equ`), and the guard-alignment results:
interpretation, state interpretation and the policy scheduler preserve `galigned`, each proved by
`galigned_coind` over an inductive proof relation; round-robin scheduling of branch-free pools is
branch-free (← `CTree/Interp/Yield/SBisim.v`, lines 1097-1139 and 1450-1897). Also holds
`interp_schedule_fair_guard_equ` (← `Policy.v`) and `interp_schedule_nd_guard_equ`
(← `Nondeterministic.v`), which need the alignment theorems.
-/

@[expose] public section
namespace Tisl.Yield
open CTree CTree.FixedPoint
open Event (Effect)

/-- Instrumented scheduling respects pointwise-equal pools. -/
theorem instr_schedule_pool_equ {Sg : Type} {B : Effect.{0}} [Bn -< B] (n : Nat)
    (v v' : Pool (stateE Sg) B n) (focus : Option (Fin n)) (σ : Sg) (hvv : pool_equ v v') :
    instr_schedule n v focus σ = instr_schedule n v' focus σ := by
  rw [Vector.ext fun i h => hvv ⟨i, h⟩]

/-! ## Pools up to finitely many leading guards -/

section PoolGuardEqu
variable {E B : Effect.{0}}

/-- The slotwise lift of `guard_equ`. -/
def pool_guard_equ {n : Nat} (ts us : Pool E B n) : Prop := ∀ i : Fin n, guard_equ ts[i] us[i]

theorem pool_equ_guard {n} (ts us : Pool E B n) (h : pool_equ ts us) : pool_guard_equ ts us :=
  fun i => guard_equ_equ _ _ (h i)

theorem pool_replace_current {n} (ts : Pool E B n) (i : Fin n) : pool_equ (ts.set i ts[i]) ts :=
  fun j => by simp

theorem pool_equ_guard_trans {n} (ts us vs : Pool E B n) (heq : pool_equ ts us)
    (h : pool_guard_equ us vs) : pool_guard_equ ts vs :=
  fun i => guard_equ_trans _ _ _ (guard_equ_equ _ _ (heq i)) (h i)

theorem pool_guard_equ_replace {N} (ts us : Pool E B N) (i : Fin N) (x : Thread E B)
    (hp : pool_guard_equ ts us) : pool_guard_equ (ts.set i x) (us.set i x) :=
  vector_replace_pointwise (fun a b : Thread E B => guard_equ a b) ts us i x x
    (fun j _ => hp j) (.refl x)

theorem pool_guard_equ_remove {N} (ts us : Pool E B (N + 1)) (i : Fin (N + 1))
    (hp : pool_guard_equ ts us) : pool_guard_equ (ts.eraseIdx i) (us.eraseIdx i) :=
  vector_remove_pointwise (fun a b : Thread E B => guard_equ a b) ts us i fun j _ => hp j

theorem pool_guard_equ_cons {N} (x : Thread E B) (ts us : Pool E B N)
    (hp : pool_guard_equ ts us) : pool_guard_equ (Vector.cons x ts) (Vector.cons x us) :=
  vector_cons_pointwise (fun a b : Thread E B => guard_equ a b) x x ts us (.refl x) hp

end PoolGuardEqu

/-! ## Interpretation preserves guard alignment -/

section HandlerAlign
variable {E F B D : Effect.{u}} {X Y : Type (max u v)} {S : Type u}

private theorem under_guards {t a b : CTree.{u,v} F D Y} {n}
    (ht : t ≅ guards n a) (h : a ≅ b) : t ≅ guards n b :=
  equ_trans ht (guards_equ n a b h)

/-- Proof relation for `interp_galigned` (Rocq `interp_rel`): interpreted aligned trees, or an
interpreted handler answer bound to aligned continuations, each behind finitely many guards. -/
inductive InterpRel (run : CTree.{u,v} E B X → S → CTree.{u,v} F D Y) :
    Rel (CTree.{u,v} F D Y) (CTree.{u,v} F D Y)
  | tree (n m : Nat) (t u : CTree.{u,v} E B X) (s : S) {T U} :
      galigned t u → T ≅ guards n (run t s) → U ≅ guards m (run u s) → InterpRel run T U
  | bind (n m : Nat) {A : Type (max u v)} (a : CTree.{u,v} F D A)
      (k k' : A → CTree.{u,v} E B X) (s : A → S) {T U} : (∀ x, galigned (k x) (k' x)) →
      T ≅ guards n (a >>= fun x => .guard (run (k x) (s x))) →
      U ≅ guards m (a >>= fun x => .guard (run (k' x) (s x))) → InterpRel run T U

theorem interp_rel_bind_step (run : CTree.{u,v} E B X → S → CTree.{u,v} F D Y)
    (n m : Nat) {A : Type (max u v)} (a : CTree.{u,v} F D A)
    (k k' : A → CTree.{u,v} E B X) (s : A → S) {T U} (hk : ∀ x, galigned (k x) (k' x))
    (hT : T ≅ guards n (a >>= fun x => .guard (run (k x) (s x))))
    (hU : U ≅ guards m (a >>= fun x => .guard (run (k' x) (s x)))) :
    GalignF (InterpRel run) T U := by
  have head (f : A → CTree.{u,v} F D Y) : (a >>= f) ≅ a.observe.toTree >>= f :=
    equ_of_observe_eq (by simp only [observe_bind, observe_toTree])
  have L := under_guards hT (head _)
  have R := under_guards hU (head _)
  generalize a.observe = o at L R
  cases o with
  | ret x =>
    exact .guard n m _ _ (by rw [← guards_guard]; exact L) (by rw [← guards_guard]; exact R)
      (.tree 0 0 _ _ _ (hk x) (equ_refl _) (equ_refl _))
  | stuck => exact .stuck n m L R
  | guard t =>
    exact .guard n m _ _ (by rw [← guards_guard]; exact L) (by rw [← guards_guard]; exact R)
      (.bind 0 0 t k k' s hk (equ_refl _) (equ_refl _))
  | step t => exact .step n m _ _ L R (.bind 0 0 t k k' s hk (equ_refl _) (equ_refl _))
  | vis e g =>
    exact .vis n m e _ _ L R fun x => .bind 0 0 (g x) k k' s hk (equ_refl _) (equ_refl _)
  | br c g =>
    exact .br n m c _ _ L R fun x => .bind 0 0 (g x) k k' s hk (equ_refl _) (equ_refl _)

end HandlerAlign

section InterpAlign
variable {E F B D : Effect.{u}} [B -< D] {X : Type (max u v)} {A : E.I → Type (max u v)}
  (h : (e : E.I) → CTree.{u,v} F D (A e)) (dec : ∀ e, A e → E.O e)

theorem interpWith_guards (n : Nat) (t : CTree.{u,v} E B X) :
    interpWith h dec (guards n t) = guards n (interpWith h dec t) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [guards_succ, interpWith_guard, ih]

private theorem interp_rel_step (T U : CTree.{u,v} F D X)
    (hr : InterpRel (fun t (_ : PUnit.{u+1}) => interpWith (C := B) h dec t) T U) :
    GalignF (InterpRel (fun t (_ : PUnit.{u+1}) => interpWith (C := B) h dec t)) T U := by
  have head {P : CTree.{u,v} F D X} {t w : CTree.{u,v} E B X} {n a}
      (hp : P ≅ guards n (interpWith h dec t)) (hw : t ≅ guards a w) :
      P ≅ guards (n+a) (interpWith h dec w) := by
    rw [guards_add, ← interpWith_guards]
    exact under_guards hp (interpWith_equ h dec hw)
  cases hr with
  | bind n m a k k' s hk hT hU => exact interp_rel_bind_step _ n m a k k' s hk hT hU
  | tree n m t u s ha hT hU =>
    cases galigned_unfold.1 ha with
    | guard a b t' u' ht hu ha' =>
      exact .guard (n+a) (m+b) _ _ (head (a := a+1) hT ht) (head (a := b+1) hU hu)
        (.tree 0 0 t' u' s ha' (equ_refl _) (equ_refl _))
    | ret a b r ht hu => exact .ret (n+a) (m+b) r (head hT ht) (head hU hu)
    | stuck a b ht hu => exact .stuck (n+a) (m+b) (head hT ht) (head hU hu)
    | step a b t' u' ht hu ha' =>
      exact .step (n+a) (m+b) _ _ (head hT ht) (head hU hu)
        (.tree 1 1 t' u' s ha' (equ_refl _) (equ_refl _))
    | br a b c k k' ht hu hk =>
      exact .br (n+a) (m+b) _ _ _ (head hT ht) (head hU hu)
        fun x => .tree 1 1 _ _ s (hk _) (equ_refl _) (equ_refl _)
    | vis a b e k k' ht hu hk =>
      exact interp_rel_bind_step _ (n+a) (m+b) (h e) (fun x => k (dec e x))
        (fun x => k' (dec e x)) (fun _ => s) (fun x => hk (dec e x)) (head hT ht) (head hU hu)

/-- Interpreting aligned trees preserves alignment. -/
theorem interpWith_galigned (t u : CTree.{u,v} E B X) (ha : galigned t u) :
    galigned (interpWith h dec t) (interpWith h dec u) :=
  galigned_coind _ (interp_rel_step h dec) _ _ (.tree 0 0 t u ⟨⟩ ha (equ_refl _) (equ_refl _))

end InterpAlign

/-! ## State interpretation preserves guard alignment -/

section InterpStateAlign
variable {E F B D : Effect.{u}} [B -< D] {S : Type u} {X : Type (max u v)}
  {A : E.I → Type (max u v)} (h : (e : E.I) → S → CTree.{u,v} F D (A e))
  (dec : ∀ e, A e → E.O e × S)

theorem interpStateWith_guards (n : Nat) (t : CTree.{u,v} E B X) (s : S) :
    interpStateWith h dec (guards n t) s = guards n (interpStateWith h dec t s) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [guards_succ, interpStateWith_guard, ih]

/-- Proof relation for `interp_state_galigned` (Rocq `istate_rel`). -/
abbrev IstateRel := InterpRel (interpStateWith (C := B) (X := X) h dec)

theorem istate_rel_step (T U : CTree.{u,v} F D (X × S)) (hr : IstateRel (B := B) h dec T U) :
    GalignF (IstateRel (B := B) h dec) T U := by
  have head {P : CTree.{u,v} F D (X × S)} {t w : CTree.{u,v} E B X} {n a s}
      (hp : P ≅ guards n (interpStateWith h dec t s)) (hw : t ≅ guards a w) :
      P ≅ guards (n+a) (interpStateWith h dec w s) := by
    rw [guards_add, ← interpStateWith_guards]
    exact under_guards hp (interpStateWith_equ h dec hw s)
  cases hr with
  | bind n m a k k' s hk hT hU => exact interp_rel_bind_step _ n m a k k' s hk hT hU
  | tree n m t u s ha hT hU =>
    cases galigned_unfold.1 ha with
    | guard a b t' u' ht hu ha' =>
      exact .guard (n+a) (m+b) _ _ (head (a := a+1) hT ht) (head (a := b+1) hU hu)
        (.tree 0 0 t' u' s ha' (equ_refl _) (equ_refl _))
    | ret a b r ht hu => exact .ret (n+a) (m+b) (r, s) (head hT ht) (head hU hu)
    | stuck a b ht hu => exact .stuck (n+a) (m+b) (head hT ht) (head hU hu)
    | step a b t' u' ht hu ha' =>
      exact .step (n+a) (m+b) _ _ (head hT ht) (head hU hu)
        (.tree 1 1 t' u' s ha' (equ_refl _) (equ_refl _))
    | br a b c k k' ht hu hk =>
      exact .br (n+a) (m+b) _ _ _ (head hT ht) (head hU hu)
        fun x => .tree 1 1 _ _ s (hk _) (equ_refl _) (equ_refl _)
    | vis a b e k k' ht hu hk =>
      exact interp_rel_bind_step _ (n+a) (m+b) (h e s) (fun x => k (dec e x).1)
        (fun x => k' (dec e x).1) (fun x => (dec e x).2) (fun x => hk (dec e x).1)
        (head hT ht) (head hU hu)

/-- State interpretation of aligned trees from the same state preserves alignment. -/
theorem interpStateWith_galigned (t u : CTree.{u,v} E B X) (s : S) (ha : galigned t u) :
    galigned (interpStateWith h dec t s) (interpStateWith h dec u s) :=
  galigned_coind _ (istate_rel_step h dec) _ _ (.tree 0 0 t u s ha (equ_refl _) (equ_refl _))

end InterpStateAlign

section InterpSpecializations
variable {E F B D : Effect.{u}} [B -< D] {S : Type u}

theorem interp_guards {X : Type u} (h : (e : E.I) → CTree.{u,0} F D (E.O e))
    (n : Nat) (t : CTree.{u,0} E B X) : interp h (guards n t) = guards n (interp h t) :=
  interpWith_guards h _ n t

theorem interp_galigned {X : Type u} (h : (e : E.I) → CTree.{u,0} F D (E.O e))
    (t u : CTree.{u,0} E B X) (ha : galigned t u) : galigned (interp h t) (interp h u) :=
  interpWith_galigned h _ t u ha

theorem interpL_galigned {X : Type (max u v)} (h : (e : E.I) → CTree.{u,0} F D (E.O e))
    (t u : CTree.{u,v} E B X) (ha : galigned t u) : galigned (interpL h t) (interpL h u) :=
  interpWith_galigned (fun e => CTree.lift.{u,0,v} (h e)) _ t u ha

theorem interp_state_guards {X : Type u} (h : (e : E.I) → StateT S (CTree.{u,0} F D) (E.O e))
    (n : Nat) (t : CTree.{u,0} E B X) (s : S) :
    interp_state h (guards n t) s = guards n (interp_state h t s) :=
  interpStateWith_guards h _ n t s

theorem interp_state_br_node {X : Type u} (h : (e : E.I) → StateT S (CTree.{u,0} F B) (E.O e))
    (c : B.I) (k : B.O c → CTree.{u,0} E B X) (s : S) :
    interp_state h (.br c k) s = .br c fun y => .guard (interp_state h (k y) s) := rfl

theorem interp_state_galigned {X : Type u} (h : (e : E.I) → StateT S (CTree.{u,0} F D) (E.O e))
    (t u : CTree.{u,0} E B X) (s : S) (ha : galigned t u) :
    galigned (interp_state h t s) (interp_state h u s) :=
  interpStateWith_galigned h _ t u s ha

theorem interp_stateL_galigned {X : Type (max u v)}
    (h : (e : E.I) → StateT S (CTree.{u,0} F D) (E.O e))
    (t u : CTree.{u,v} E B X) (s : S) (ha : galigned t u) :
    galigned (interp_stateL h t s) (interp_stateL h u s) :=
  interpStateWith_galigned (fun e s => CTree.lift.{u,0,v} (h e s)) _ t u s ha

end InterpSpecializations

/-! ## The policy scheduler preserves guard alignment -/

section ScheduleAlign
variable {E B : Effect.{0}} [Bn -< B] (sch : Scheduler)

theorem schedule_policy_focus_guards (st : sch.sched_state) (a N : Nat)
    (ts : Pool E B (N + 1)) (i : Fin (N + 1)) (x : Thread E B) (p : GuardPath a ts[i] x) :
    GuardPath a (schedule_policy sch (N + 1) ts (some i) st)
      (schedule_policy sch (N + 1) (ts.set i x) (some i) st) := by
  have eq := schedule_policy_pool_proper sch _ _ _ (some i) st (pool_replace_current ts i)
  exact eq ▸ schedule_policy_focus_path sch N ts i st p

theorem schedule_policy_focus_guards_equ (st : sch.sched_state) (a N : Nat)
    (ts : Pool E B (N + 1)) (i : Fin (N + 1)) (x : Thread E B) (p : GuardPath a ts[i] x) :
    schedule_policy sch (N + 1) ts (some i) st ≅
      guards a (schedule_policy sch (N + 1) (ts.set i x) (some i) st) :=
  (schedule_policy_focus_guards sch st a N ts i x p).equ_guards

/-- Proof relation for `schedule_policy_galigned` (Rocq `sched_rel`): guard-equivalent pools at a
scheduler root (`node`, Rocq `sched_rel_at`), at a hidden selection branch (`choice`), or after
the selection event (`selected`), each behind finitely many guards. -/
inductive SchedRel : Rel (Completed E B) (Completed E B)
  | node (n m N : Nat) (ts us : Pool E B N) (f : Option (Fin N)) (st : sch.sched_state)
      {T U : Completed E B} : pool_guard_equ ts us →
      T ≅ guards n (schedule_policy sch N ts f st) →
      U ≅ guards m (schedule_policy sch N us f st) → SchedRel T U
  | choice (n m N a : Nat) (ts us : Pool E B (N + 1))
      (pick : Fin (a + 2) → Fin (N + 1) × sch.sched_state) {T U : Completed E B} :
      pool_guard_equ ts us →
      T ≅ (guards n (CTree.brn (a + 2) fun x => .vis (.inr (slot_index (pick x).1))
        fun _ => .guard (schedule_policy sch (N + 1) ts (some (pick x).1) (pick x).2)) : Completed E B) →
      U ≅ (guards m (CTree.brn (a + 2) fun x => .vis (.inr (slot_index (pick x).1))
        fun _ => .guard (schedule_policy sch (N + 1) us (some (pick x).1) (pick x).2)) : Completed E B) →
      SchedRel T U
  | selected (n m N : Nat) (ts us : Pool E B (N + 1)) (i : Fin (N + 1)) (st : sch.sched_state)
      {T U : Completed E B} : pool_guard_equ ts us →
      T ≅ (guards n (.vis (.inr (slot_index i)) fun _ =>
        .guard (schedule_policy sch (N + 1) ts (some i) st)) : Completed E B) →
      U ≅ (guards m (.vis (.inr (slot_index i)) fun _ =>
        .guard (schedule_policy sch (N + 1) us (some i) st)) : Completed E B) →
      SchedRel T U

/-- An unfocused selection over `ar + 1` alternatives aligns. -/
private theorem sched_rel_select (n m N ar : Nat) (ts us : Pool E B (N + 1))
    (pick : Fin (ar + 1) → Fin (N + 1) × sch.sched_state) (hp : pool_guard_equ ts us)
    {T U : Completed E B}
    (hT : T ≅ (guards n (br_alts ar fun x => .vis (.inr (slot_index (pick x).1))
      fun _ => .guard (schedule_policy sch (N + 1) ts (some (pick x).1) (pick x).2)) : Completed E B))
    (hU : U ≅ (guards m (br_alts ar fun x => .vis (.inr (slot_index (pick x).1))
      fun _ => .guard (schedule_policy sch (N + 1) us (some (pick x).1) (pick x).2)) : Completed E B)) :
    GalignF (SchedRel sch) T U := by
  cases ar with
  | zero =>
    exact .vis n m _ _ _ hT hU fun _ => .node 1 1 (N + 1) ts us _ _ hp (equ_refl _) (equ_refl _)
  | succ a =>
    exact .br n m _ _ _ hT hU fun _ => .selected 0 0 N ts us _ _ hp (equ_refl _) (equ_refl _)

private theorem sched_rel_focus (n m N : Nat) (ts us : Pool E B (N+1)) (i : Fin (N+1))
    (st : sch.sched_state) {T U : Completed E B} (hp : pool_guard_equ ts us)
    (ho : ts[i].observe = us[i].observe)
    (hT : T ≅ guards n (schedule_policy sch (N+1) ts (some i) st))
    (hU : U ≅ guards m (schedule_policy sch (N+1) us (some i) st)) :
    GalignF (SchedRel sch) T U := by
  have guarded {t q z : Completed E B} {a} (ht : t ≅ guards a q) (he : q ≅ .guard z) :
      t ≅ guards (a+1) z := by rw [← guards_guard]; exact under_guards ht he
  generalize hs : ts[i].observe = o
  have hu := ho.symm.trans hs
  cases o with
  | ret r =>
    exact .guard n m _ _ (guarded hT (schedule_policy_focused_ret_equ sch N ts i st hs))
      (guarded hU (schedule_policy_focused_ret_equ sch N us i st hu))
      (.node 0 0 N _ _ none st (pool_guard_equ_remove ts us i hp) (equ_refl _) (equ_refl _))
  | stuck =>
    exact .stuck n m (under_guards hT (schedule_policy_focused_stuck_equ sch N ts i st hs))
      (under_guards hU (schedule_policy_focused_stuck_equ sch N us i st hu))
  | guard t =>
    exact .guard n m _ _ (guarded hT (schedule_policy_focused_guard_equ sch N ts i t st hs))
      (guarded hU (schedule_policy_focused_guard_equ sch N us i t st hu))
      (.node 0 0 _ _ _ _ _ (pool_guard_equ_replace ts us i t hp) (equ_refl _) (equ_refl _))
  | step t =>
    exact .step n m _ _ (under_guards hT (schedule_policy_focused_step_equ sch N ts i t st hs))
      (under_guards hU (schedule_policy_focused_step_equ sch N us i t st hu))
      (.node 1 1 _ _ _ _ _ (pool_guard_equ_replace ts us i t hp) (equ_refl _) (equ_refl _))
  | br c k =>
    exact .br n m c _ _ (under_guards hT (schedule_policy_focused_br_equ sch N ts i k st hs))
      (under_guards hU (schedule_policy_focused_br_equ sch N us i k st hu))
      fun x => .node 1 1 _ _ _ _ _ (pool_guard_equ_replace ts us i (k x) hp)
        (equ_refl _) (equ_refl _)
  | vis e k =>
    rcases e with ⟨⟩ | ⟨⟩ | e
    · exact .guard n m _ _ (guarded hT (schedule_policy_focused_yield_equ sch N ts i k st hs))
        (guarded hU (schedule_policy_focused_yield_equ sch N us i k st hu))
        (.node 0 0 _ _ _ none st (pool_guard_equ_replace ts us i _ hp) (equ_refl _) (equ_refl _))
    · exact .guard n m _ _ (guarded hT (schedule_policy_focused_fork_equ sch N ts i k st hs))
        (guarded hU (schedule_policy_focused_fork_equ sch N us i k st hu))
        (.node 0 0 _ _ _ (some i.succ) st
          (pool_guard_equ_cons _ _ _ (pool_guard_equ_replace ts us i _ hp)) (equ_refl _) (equ_refl _))
    · exact .vis n m (.inl e) _ _
        (under_guards hT (schedule_policy_focused_user_event_equ sch N ts i e k st hs))
        (under_guards hU (schedule_policy_focused_user_event_equ sch N us i e k st hu))
        fun x => .node 1 1 _ _ _ _ _ (pool_guard_equ_replace ts us i (k x) hp)
          (equ_refl _) (equ_refl _)

theorem sched_rel_step (T U : Completed E B) (hr : SchedRel sch T U) :
    GalignF (SchedRel sch) T U := by
  match hr with
  | .choice n m N a ts us pick hp hT hU =>
    exact .br n m _ _ _ hT hU fun _ => .selected 0 0 N ts us _ _ hp (equ_refl _) (equ_refl _)
  | .selected n m N ts us i st hp hT hU =>
    exact .vis n m _ _ _ hT hU fun _ => .node 1 1 (N+1) ts us (some i) st hp (equ_refl _) (equ_refl _)
  | .node n m 0 ts us none st hp hT hU =>
    exact .ret n m ⟨⟩ (under_guards hT (schedule_policy_empty_equ sch ts st))
      (under_guards hU (schedule_policy_empty_equ sch us st))
  | .node n m (N + 1) ts us none st hp hT hU =>
    exact sched_rel_select sch n m N _ ts us (sch.sched_pick N st) hp
      (under_guards hT (schedule_policy_no_focus_nonempty sch N ts st))
      (under_guards hU (schedule_policy_no_focus_nonempty sch N us st))
  | .node n m 0 ts us (some i) st hp hT hU => exact i.elim0
  | .node n m (N + 1) ts us (some i) st hp hT hU =>
    obtain ⟨a, b, x, y, px, py, hxy⟩ := guard_equ_guards _ _ (hp i)
    apply sched_rel_focus sch (n+a) (m+b) N (ts.set i x) (us.set i y) i st
    · exact vector_replace_pointwise (fun p q : Thread E B => guard_equ p q)
        ts us i x y (fun j _ => hp j) (.rel (.inl hxy))
    · simpa using hxy
    · rw [guards_add]
      exact under_guards hT (schedule_policy_focus_guards_equ sch st a N ts i x px)
    · rw [guards_add]
      exact under_guards hU (schedule_policy_focus_guards_equ sch st b N us i y py)

/-- The policy scheduler aligns guard-equivalent pools. -/
theorem schedule_policy_galigned (N : Nat) (ts us : Pool E B N) (f : Option (Fin N))
    (st : sch.sched_state) (hp : pool_guard_equ ts us) :
    galigned (schedule_policy sch N ts f st) (schedule_policy sch N us f st) :=
  galigned_coind _ (sched_rel_step sch) _ _ (.node 0 0 N ts us f st hp (equ_refl _) (equ_refl _))

/-- …also after projecting the selection events to silent steps. -/
theorem erased_schedule_policy_galigned (N : Nat) (ts us : Pool E B N) (f : Option (Fin N))
    (st : sch.sched_state) (hp : pool_guard_equ ts us) :
    galigned (project_scheduled (schedule_policy sch N ts f st))
      (project_scheduled (schedule_policy sch N us f st)) :=
  interpL_galigned _ _ _ (schedule_policy_galigned sch N ts us f st hp)

end ScheduleAlign

/-! ## Nondeterministic and round-robin specializations -/

section ScheduleAlignmentSpecializations
variable {E B : Effect.{0}} [Bn -< B]

theorem schedule_focus_guards (a N : Nat) (ts : Pool E B (N + 1)) (i : Fin (N + 1))
    (x : Thread E B) (hx : GuardPath a ts[i] x) :
    schedule (N + 1) ts (some i) ≅ guards a (schedule (N + 1) (ts.set i x) (some i)) :=
  schedule_policy_focus_guards_equ nd_scheduler ⟨⟩ a N ts i x hx

theorem schedule_galigned (N : Nat) (ts us : Pool E B N) (f : Option (Fin N))
    (hp : pool_guard_equ ts us) : galigned (schedule N ts f) (schedule N us f) :=
  schedule_policy_galigned nd_scheduler N ts us f ⟨⟩ hp

theorem schedule_rr_galigned (N : Nat) (ts us : Pool E B N) (f : Option (Fin N)) (cursor : Nat)
    (hp : pool_guard_equ ts us) :
    galigned (schedule_rr N ts f cursor) (schedule_rr N us f cursor) :=
  schedule_policy_galigned rr_scheduler N ts us f cursor hp

theorem erased_schedule_galigned (N : Nat) (ts us : Pool E B N) (f : Option (Fin N))
    (hp : pool_guard_equ ts us) :
    galigned (project_scheduled (schedule N ts f)) (project_scheduled (schedule N us f)) :=
  erased_schedule_policy_galigned nd_scheduler N ts us f ⟨⟩ hp

theorem erased_schedule_rr_galigned (N : Nat) (ts us : Pool E B N) (f : Option (Fin N))
    (cursor : Nat) (hp : pool_guard_equ ts us) :
    galigned (project_scheduled (schedule_rr N ts f cursor))
      (project_scheduled (schedule_rr N us f cursor)) :=
  erased_schedule_policy_galigned rr_scheduler N ts us f cursor hp

end ScheduleAlignmentSpecializations

/-- Round-robin introduces no branch, including at a singleton boundary. -/
theorem branchfree_schedule_rr {E B : Effect.{0}} [Bn -< B] (n : Nat) (ts : Pool E B n)
    (focus : Option (Fin n)) (cursor : Nat) (hbf : pool_branchfree ts) :
    BranchFree (schedule_rr n ts focus cursor) := by
  revert n ts focus cursor hbf
  coinduction R hR CIH
  intro n ts focus cursor hbf
  change branchfreeF R (schedule_rr n ts focus cursor).observe
  have guarded {q : Completed E B} (hq : R q) : R (.guard q) :=
    b_chain hR _ (show branchfreeF R (.guard q) from .guard q hq)
  match n, ts, focus, hbf with
  | 0, ts, none, _ => rw [schedule_rr_empty_none]; exact .ret _
  | n + 1, ts, none, hbf =>
    rw [schedule_rr_no_focus_nonempty]
    exact .vis _ _ fun _ => guarded (CIH _ ts _ _ hbf)
  | 0, _, some i, _ => exact i.elim0
  | n + 1, ts, some i, hbf =>
    have Hi := (branchfree_unfold _).1 (hbf i)
    generalize hobs : ts[i].observe = o at Hi
    cases Hi with
    | ret r =>
      rw [schedule_rr_focused_ret n ts i cursor hobs]
      exact .guard _ (CIH n _ none cursor (pool_branchfree_remove ts i hbf))
    | stuck => rw [schedule_rr_focused_stuck n ts i cursor hobs]; exact .stuck
    | step t ht =>
      rw [schedule_rr_focused_step n ts i t cursor hobs]
      exact .step _ (guarded (CIH _ _ _ _ (pool_branchfree_replace ts i t hbf ht)))
    | guard t ht =>
      rw [schedule_rr_focused_guard n ts i t cursor hobs]
      exact .guard _ (CIH _ _ _ _ (pool_branchfree_replace ts i t hbf ht))
    | vis e k hk =>
      rcases e with ⟨⟩ | ⟨⟩ | e
      · rw [schedule_rr_focused_yield n ts i k cursor hobs]
        exact .guard _ (CIH _ _ _ _ (pool_branchfree_replace ts i _ hbf (hk ⟨⟩)))
      · rw [schedule_rr_focused_fork n ts i k cursor hobs]
        exact .guard _ (CIH _ _ _ _
          (pool_branchfree_cons _ _ (hk true) (pool_branchfree_replace ts i _ hbf (hk false))))
      · rw [schedule_rr_focused_user_event n ts i e k cursor hobs]
        exact .vis _ _ fun z => guarded (CIH _ _ _ _ (pool_branchfree_replace ts i _ hbf (hk z)))

/-! ## Guard-equivalent pools under the instrumented runners (moved from `Policy.v` and
`Nondeterministic.v`) -/

/-- Guard-equivalent pools are bisimilar under the policy runner. -/
theorem interp_schedule_fair_guard_equ {E : Effect.{0}} {W Sg : Type} (sch : Scheduler)
    (h : (e : E.I) → StateT Sg (ctreeW.{0,0} W Bn) (E.O e)) (n : Nat) (ts us : Pool E Bn n)
    (focus : Option (Fin n)) (st : sch.sched_state) (σ : Sg) (hp : pool_guard_equ ts us) :
    interp_schedule_fair sch h n ts focus st σ ~ interp_schedule_fair sch h n us focus st σ :=
  galigned_sbisim _ _
    (interp_stateL_galigned _ _ _ σ (schedule_policy_galigned sch n ts us focus st hp))

/-- Guard-equivalent pools are bisimilar under nondeterministic scheduling, for every focus and
state. -/
theorem interp_schedule_nd_guard_equ {E F B : Effect.{0}} [Bn -< B] {Sg : Type}
    (handler : (e : E.I) → StateT Sg (CTree.{0,0} F B) (E.O e)) (n : Nat) (ts us : Pool E B n)
    (focus : Option (Fin n)) (σ : Sg) (hp : pool_guard_equ ts us) :
    interp_schedule_nd handler n ts focus σ ~ interp_schedule_nd handler n us focus σ :=
  galigned_sbisim _ _ (interp_stateL_galigned _ _ _ σ (erased_schedule_galigned n ts us focus hp))

end Tisl.Yield
