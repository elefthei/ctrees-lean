/- SPDX-License-Identifier: MIT -/
module

public import Examples.Yield.Util

/-! Scheduling yielding and forking threads (← Yield/Par.v). -/

@[expose] public section
namespace Examples.Yield
open Event CTree FixedPoint

@[implicit_reducible] def yieldE : Effect.{0} := ⟨PUnit, fun _ ↦ PUnit⟩
@[implicit_reducible] def forkE : Effect.{0} := ⟨PUnit, fun _ ↦ Bool⟩
@[implicit_reducible] def spawnE : Effect.{0} := ⟨PUnit, fun _ ↦ PUnit⟩
abbrev thread (E : Effect.{0}) := CTree.{0,0} (yieldE ⊕ₑ forkE ⊕ₑ E) voidE PUnit.{1}
abbrev completed (E : Effect.{0}) := CTree.{0,1} (yieldE ⊕ₑ spawnE ⊕ₑ E) Bn PUnit.{2}
abbrev vec (E : Effect.{0}) (n : Nat) := Fin n → thread E

structure SchedState (E : Effect.{0}) : Type 1 where
  n : Nat
  pool : vec E n
  focus : Option (Fin n)

variable {E : Effect.{0}}

def schedule_match :
    SchedState E → CTree.{0,1} (yieldE ⊕ₑ spawnE ⊕ₑ E) Bn (SchedState E ⊕ PUnit.{2})
  | ⟨0, _, none⟩ => pure (.inr ⟨⟩)
  | ⟨0, _, some i⟩ => i.elim0
  | ⟨n + 1, v, none⟩ => .vis (.inl ⟨⟩) fun _ ↦
      CTree.brn (n + 1) fun i' ↦ pure (.inl ⟨n+1, v, some i'⟩)
  | ⟨n + 1, v, some i⟩ => match (v i).head with
    | .ret _ => pure (.inl ⟨n, remove_vec v i, none⟩)
    | .br c _ => nomatch c
    | .guard t => pure (.inl ⟨n+1, replace_vec v i t, some i⟩)
    | .step t => .step (pure (.inl ⟨n+1, replace_vec v i t, some i⟩))
    | .stuck => .stuck
    | .vis (.inl _) k => pure (.inl ⟨n+1, replace_vec v i (k ⟨⟩), none⟩)
    | .vis (.inr (.inl _)) k => .vis (.inr (.inl ⟨⟩)) fun _ ↦
        pure (.inl ⟨n+2, cons_vec (k true) (replace_vec v i (k false)), some i.succ⟩)
    | .vis (.inr (.inr e)) k => .vis (.inr (.inr e)) fun x ↦
        pure (.inl ⟨n+1, replace_vec v i (k x), some i⟩)

def schedule (n : Nat) (v : vec E n) (focus : Option (Fin n)) : completed E :=
  .iter ⟨n, v, focus⟩ schedule_match

theorem head_schedule (n : Nat) (v : vec E n) (focus : Option (Fin n)) :
    (schedule n v focus).head = (schedule_match ⟨n, v, focus⟩ >>= CTree.iterK schedule_match).head :=
  head_iter _ _

local notation "Yld" => Sum.inl PUnit.unit
local notation "Spn" => Sum.inr (Sum.inl PUnit.unit)

variable {n : Nat}

private def choices (v : vec E n) : completed E :=
  CTree.brn n fun j ↦ .guard (schedule n v (some j))

private theorem choices_bisim (v : vec E n) :
    choices v ~ CTree.brn n (fun j ↦ schedule n v (some j)) :=
  sb_br_id _ _ _ fun _ ↦ sb_guard _

private theorem idle_zero (v : vec E 0) : (schedule 0 v none).head = .ret ⟨⟩ := by
  rw [head_schedule]; rfl

private theorem idle_succ (v : vec E (n+1)) :
    (schedule (n+1) v none).head = .vis Yld (fun _ ↦ choices v) := by
  rw [head_schedule]; rfl

private abbrev ThreadHead (E : Effect.{0}) :=
  CTreeF (yieldE ⊕ₑ forkE ⊕ₑ E) voidE PUnit.{1} (thread E)

private abbrev SchedHead (E : Effect.{0}) :=
  CTreeF (yieldE ⊕ₑ spawnE ⊕ₑ E) Bn PUnit.{2} (completed E)

/-- Dispatch one layer of the running thread, keeping the rest of the pool fixed. -/
private def focusHead (v : vec E (n+1)) (i : Fin (n+1)) : ThreadHead E → SchedHead E
  | .ret _ => .guard (schedule n (remove_vec v i) none)
  | .br c _ => nomatch c
  | .guard a => .guard (schedule (n+1) (replace_vec v i a) (some i))
  | .step a => .step (.guard (schedule (n+1) (replace_vec v i a) (some i)))
  | .stuck => .stuck
  | .vis (.inl _) k => .guard (schedule (n+1) (replace_vec v i (k ⟨⟩)) none)
  | .vis (.inr (.inl _)) k => .vis Spn fun _ ↦
      .guard (schedule (n+2) (cons_vec (k true) (replace_vec v i (k false))) (some i.succ))
  | .vis (.inr (.inr e)) k => .vis (.inr (.inr e)) fun x ↦
      .guard (schedule (n+1) (replace_vec v i (k x)) (some i))

private theorem head_focus (v : vec E (n+1)) (i : Fin (n+1)) :
    (schedule (n+1) v (some i)).head = focusHead v i (v i).head := by
  rw [head_schedule, schedule_match]
  cases (v i).head with
  | br c _ => exact nomatch c
  | vis e k => rcases e with _ | _ | _ <;> rfl
  | _ => rfl

private theorem head_focus_replace (v : vec E (n+1)) (i : Fin (n+1)) (a : thread E) :
    (schedule (n+1) (replace_vec v i a) (some i)).head = focusHead v i a.head := by
  rw [head_focus, replace_vec_eq]
  cases a.head with
  | br c _ => exact nomatch c
  | vis e k => rcases e with _ | _ | _ <;> simp [focusHead, replace_vec_twice]
  | _ => simp [focusHead, replace_vec_twice, ← remove_vec_replace_vec_eq]

local notation:max "SchedLabel " E:arg => (Label (yieldE ⊕ₑ spawnE ⊕ₑ E) : Type 2)

private inductive Dispatch (v : vec E (n+1)) (i : Fin (n+1)) (s : thread E) :
    SchedLabel E → completed E → Prop
  | ret {l r} : visible s (.ret ⟨⟩) → trans l (schedule n (remove_vec v i) none) r →
      Dispatch v i s l r
  | step {a} : visible s (.step a) →
      Dispatch v i s .tau (.guard (schedule (n+1) (replace_vec v i a) (some i)))
  | yielding {k l r} : visible s (.vis Yld k) →
      trans l (schedule (n+1) (replace_vec v i (k ⟨⟩)) none) r → Dispatch v i s l r
  | fork {k} : visible s (.vis Spn k) → Dispatch v i s (.obs Spn ⟨⟩)
      (.guard (schedule (n+2) (cons_vec (k true) (replace_vec v i (k false))) (some i.succ)))
  | external {e k} (x : E.O e) : visible s (.vis (.inr (.inr e)) k) →
      Dispatch v i s (.obs (.inr (.inr e)) x)
        (.guard (schedule (n+1) (replace_vec v i (k x)) (some i)))

private theorem Dispatch.guard {v : vec E (n+1)} {i} {s a : thread E} {l r}
    (he : Exposes s (.guard a)) (h : Dispatch v i a l r) : Dispatch v i s l r := by
  cases h with
  | ret hv h => exact .ret (.guard he hv) h
  | step hv => exact .step (.guard he hv)
  | yielding hv h => exact .yielding (.guard he hv) h
  | fork hv => exact .fork (.guard he hv)
  | external x hv => exact .external x (.guard he hv)

/-- A transition is dispatched at the first visible layer, not at a preceding guard. -/
private theorem focus_inv {v : vec E (n+1)} {i : Fin (n+1)} {l : SchedLabel E} {r : completed E}
    (h : trans l (schedule (n+1) v (some i)) r) : Dispatch v i (v i) l r := by
  obtain ⟨m, hm⟩ := trans_iff_exists_within.1 h
  have go {s : thread E} (hs : transWithin m l (schedule (n+1) (replace_vec v i s) (some i)) r) :
      Dispatch v i s l r := by
    clear hm
    induction m generalizing s with
    | zero => cases hs
    | succ m ih =>
      unfold transWithin at hs
      rw [head_focus_replace] at hs
      cases he : s.head with
      | br c _ => exact nomatch c
      | stuck => rw [he] at hs; cases hs
      | guard t =>
        rw [he] at hs
        cases hs with
        | guard ht =>
          exact .guard (exposes_iff_head.2 he) (ih ht)
      | ret x =>
        rw [he] at hs
        cases hs with
        | guard ht => exact .ret (.ret (exposes_iff_head.2 he)) (trans_iff_exists_within.2 ⟨_, ht⟩)
      | step a =>
        rw [he] at hs
        cases hs
        exact .step (.step (exposes_iff_head.2 he))
      | vis e k =>
        rcases e with _ | _ | e <;> rw [he] at hs
        · cases hs with
          | guard ht =>
            exact .yielding (.vis (exposes_iff_head.2 he)) (trans_iff_exists_within.2 ⟨_, ht⟩)
        · cases hs
          exact .fork (.vis (exposes_iff_head.2 he))
        · cases hs
          exact .external _ (.vis (exposes_iff_head.2 he))
  exact go (s := v i) (by simpa [replace_vec] using hm)

private theorem focus_intro {v : vec E (n+1)} {i : Fin (n+1)} {l : SchedLabel E}
    {r : completed E} {a : thread E} (hv : visible (v i) a)
    (h : HeadStep l (focusHead v i a.head) r) : trans l (schedule (n+1) v (some i)) r := by
  have go {s b : thread E} (hv : visible s b) (h : HeadStep l (focusHead v i b.head) r) :
      trans l (schedule (n+1) (replace_vec v i s) (some i)) r := by
    induction hv with
    | @br _ c => exact nomatch c
    | guard he _ ih =>
      rw [trans_iff_headStep, head_focus_replace, he.head_eq]
      exact trans.guard (ih h)
    | ret he | step he | vis he =>
      rw [trans_iff_headStep, head_focus_replace, he.head_eq]
      exact h
  simpa [replace_vec] using go hv h

private theorem idle_zero_inv {v : vec E 0} {l r} (h : trans l (schedule 0 v none) r) :
    l = .val (⟨⟩ : PUnit.{2}) := by
  rw [trans_iff_headStep, idle_zero] at h
  exact (trans_ret_inv h).2

private theorem idle_succ_inv {v : vec E (n+1)} {l r} (h : trans l (schedule (n+1) v none) r) :
    l = .obs Yld ⟨⟩ ∧ r = choices v := by
  rw [trans_iff_headStep, idle_succ] at h
  obtain ⟨_, rfl, rfl⟩ := trans_vis_inv h
  exact ⟨rfl, rfl⟩

private theorem idle_pick (v : vec E (n+1)) :
    trans (.obs Yld ⟨⟩ : SchedLabel E) (schedule (n+1) v none) (choices v) := by
  rw [trans_iff_headStep, idle_succ]
  exact HeadStep.obs (E := yieldE ⊕ₑ spawnE ⊕ₑ E) (e := Yld) ⟨⟩

private theorem thread_visible_trans {s a t : thread E} {l} (hv : visible s a)
    (h : trans l a t) : trans l s t := by
  induction hv with
  | @br _ c => exact nomatch c
  | guard he _ ih => exact he.trans_iff.2 (trans.guard (ih h))
  | ret he | step he | vis he => exact he.trans_iff.2 h

private theorem visible_internal {s t : thread E} {l} (h : trans l s t) :
    (l = .tau → visible s (.step t)) ∧ (l = .val (⟨⟩ : PUnit.{1}) → visible s (.ret ⟨⟩)) := by
  rw [trans_iff_headStep] at h
  generalize he : s.head = o at h
  induction h using HeadStep.induct generalizing s with
  | @br c => exact nomatch c
  | guard _ ih =>
    exact ⟨fun hl ↦ .guard (exposes_iff_head.2 he) ((ih rfl).1 hl),
      fun hl ↦ .guard (exposes_iff_head.2 he) ((ih rfl).2 hl)⟩
  | step => exact ⟨fun _ ↦ .step (exposes_iff_head.2 he), nofun⟩
  | val => exact ⟨nofun, fun _ ↦ .ret (exposes_iff_head.2 he)⟩
  | obs => exact ⟨nofun, nofun⟩

theorem trans_schedule_val_1 {X : Type 1} {x : X} {v : vec E n} {i t}
    (h : trans (.val x) (schedule n v (some i)) t) : n = 1 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    cases focus_inv h with
    | ret _ ht =>
      cases n with
      | zero => rfl
      | succ _ => cases (idle_succ_inv ht).1
    | yielding _ ht => cases (idle_succ_inv ht).1

theorem trans_schedule_thread_val {v : vec E 1} {i t}
    (h : trans (.val (⟨⟩ : PUnit.{2})) (schedule 1 v (some i)) t) :
    trans (.val (⟨⟩ : PUnit.{1})) (v i) .stuck := by
  cases focus_inv h with
  | ret hv _ => exact thread_visible_trans hv .val
  | yielding _ ht => cases (idle_succ_inv ht).1

theorem trans_schedule_obs_yield_None {v : vec E n} {t}
    (h : trans (.obs Yld ⟨⟩ : SchedLabel E) (schedule n v none) t) :
    ∃ n', n = n' + 1 ∧ t ~ CTree.brn n (fun i ↦ schedule n v (some i)) := by
  cases n with
  | zero => cases idle_zero_inv h
  | succ n => exact ⟨n, rfl, (idle_succ_inv h).2.symm ▸ choices_bisim v⟩

theorem trans_schedule_obs_yield_Some {v : vec E (n+1)} {i t}
    (h : trans (.obs Yld ⟨⟩ : SchedLabel E) (schedule (n+1) v (some i)) t) :
    (∃ n', n = n' + 1 ∧ trans (.val (⟨⟩ : PUnit.{1})) (v i) .stuck ∧
      t ~ CTree.brn n (fun j ↦ schedule n (remove_vec v i) (some j))) ∨
    (∃ k, visible (v i) (.vis Yld k) ∧
      t ~ CTree.brn (n+1) (fun j ↦ schedule (n+1) (replace_vec v i (k ⟨⟩)) (some j))) := by
  cases focus_inv h with
  | ret hv ht =>
    obtain ⟨m, hm, hb⟩ := trans_schedule_obs_yield_None ht
    exact .inl ⟨m, hm, thread_visible_trans hv .val, hb⟩
  | yielding hv ht =>
    obtain ⟨_, _, hb⟩ := trans_schedule_obs_yield_None ht
    exact .inr ⟨_, hv, hb⟩

theorem trans_schedule_obs_e_none {v : vec E n} {e x t}
    (h : trans (.obs (.inr e) x : SchedLabel E) (schedule n v none) t) : False := by
  cases n with
  | zero => cases idle_zero_inv h
  | succ _ => cases (idle_succ_inv h).1

theorem trans_schedule_obs_spawn_some {v : vec E n} {i t}
    (h : trans (.obs Spn ⟨⟩ : SchedLabel E) (schedule n v (some i)) t) :
    ∃ k, visible (v i) (.vis Spn k) ∧
      t ~ schedule (n+1) (cons_vec (k true) (replace_vec v i (k false))) (some i.succ) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    cases focus_inv h with
    | ret _ ht | yielding _ ht => exact (trans_schedule_obs_e_none ht).elim
    | fork hv => exact ⟨_, hv, sb_guard _⟩

theorem trans_schedule_obs_e_some {v : vec E n} {i e x t}
    (h : trans (.obs (.inr (.inr e)) x : SchedLabel E) (schedule n v (some i)) t) :
    ∃ k, visible (v i) (.vis (.inr (.inr e)) k) ∧
      t ~ schedule n (replace_vec v i (k x)) (some i) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    cases focus_inv h with
    | ret _ ht | yielding _ ht => exact (trans_schedule_obs_e_none ht).elim
    | external x hv => exact ⟨_, hv, sb_guard _⟩

theorem trans_schedule_thread_tau_none {v : vec E n} {t} (h : trans .tau (schedule n v none) t) :
    False := by
  cases n with
  | zero => cases idle_zero_inv h
  | succ _ => cases (idle_succ_inv h).1

theorem trans_schedule_thread_tau_some {v : vec E n} {i t}
    (h : trans .tau (schedule n v (some i)) t) :
    ∃ a, trans .tau (v i) a ∧ t ~ schedule n (replace_vec v i a) (some i) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    cases focus_inv h with
    | ret _ ht | yielding _ ht => exact (trans_schedule_thread_tau_none ht).elim
    | step hv => exact ⟨_, thread_visible_trans hv .step, sb_guard _⟩

theorem trans_thread_schedule_val_1 {v : vec E 1} {i t}
    (h : trans (.val (⟨⟩ : PUnit.{1})) (v i) t) :
    trans (.val (⟨⟩ : PUnit.{2})) (schedule 1 v (some i)) .stuck := by
  apply focus_intro ((visible_internal h).2 rfl)
  apply trans.guard
  rw [trans_iff_headStep, idle_zero]
  exact .val

theorem trans_thread_schedule_val_SS {v : vec E (n+2)} {i t}
    (h : trans (.val (⟨⟩ : PUnit.{1})) (v i) t) :
    ∃ r, trans (.obs Yld ⟨⟩ : SchedLabel E) (schedule (n+2) v (some i)) r ∧
      r ~ CTree.brn (n+1) (fun j ↦ schedule (n+1) (remove_vec v i) (some j)) :=
  ⟨_, focus_intro ((visible_internal h).2 rfl) (trans.guard (idle_pick _)), choices_bisim _⟩

theorem trans_thread_schedule_tau {v : vec E (n+1)} {i t} (h : trans .tau (v i) t) :
    ∃ r, trans .tau (schedule (n+1) v (some i)) r ∧
      r ~ schedule (n+1) (replace_vec v i t) (some i) :=
  ⟨_, focus_intro ((visible_internal h).1 rfl) trans.step, sb_guard _⟩

theorem visible_yield_trans_schedule {v : vec E (n+1)} {i k} (h : visible (v i) (.vis Yld k)) :
    ∃ r, trans (.obs Yld ⟨⟩ : SchedLabel E) (schedule (n+1) v (some i)) r ∧
      r ~ CTree.brn (n+1) (fun j ↦ schedule (n+1) (replace_vec v i (k ⟨⟩)) (some j)) :=
  ⟨_, focus_intro h (trans.guard (idle_pick _)), choices_bisim _⟩

theorem visible_fork_trans_schedule {v : vec E (n+1)} {i k} (h : visible (v i) (.vis Spn k)) :
    ∃ r, trans (.obs Spn ⟨⟩ : SchedLabel E) (schedule (n+1) v (some i)) r ∧
      r ~ schedule (n+2) (cons_vec (k true) (replace_vec v i (k false))) (some i.succ) :=
  ⟨_, focus_intro h (HeadStep.obs (E := yieldE ⊕ₑ spawnE ⊕ₑ E) (e := Spn) ⟨⟩), sb_guard _⟩

theorem visible_E_trans_schedule {v : vec E (n+1)} {i e k} (x : E.O e)
    (h : visible (v i) (.vis (.inr (.inr e)) k)) :
    ∃ r, trans (.obs (.inr (.inr e)) x : SchedLabel E) (schedule (n+1) v (some i)) r ∧
      r ~ schedule (n+1) (replace_vec v i (k x)) (some i) :=
  ⟨_, focus_intro h (HeadStep.obs (E := yieldE ⊕ₑ spawnE ⊕ₑ E) (e := .inr (.inr e)) x), sb_guard _⟩

private theorem replace_perm {n} {v w : vec E n} (p : Equiv.Perm (Fin n))
    (h : ∀ j, v j ~ w (p j)) (i : Fin n) {t u : thread E} (htu : t ~ u) (j : Fin n) :
    replace_vec v i t j ~ replace_vec w (p i) u (p j) := by
  by_cases e : i = j
  · subst j; simpa using htu
  · rw [replace_vec_neq _ _ _ _ e, replace_vec_neq _ _ _ _ (p.injective.ne e)]
    exact h j

private theorem cons_perm {n} {v w : vec E n} (p : Equiv.Perm (Fin n))
    (h : ∀ j, v j ~ w (p j)) {t u : thread E} (htu : t ~ u) (j : Fin (n+1)) :
    cons_vec t v j ~ cons_vec u w (cons_permutation p j) := by
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simpa [cons_vec] using htu
  · simpa [cons_vec] using h i

private theorem brn_perm_chain {R : Rel (completed E) (completed E)} (hR : Chain (sb Eq) R)
    {n} (p : Equiv.Perm (Fin n)) {k k' : Fin n → completed E}
    (hk : ∀ j, R (k j) (k' (p j))) : R (CTree.brn n k) (CTree.brn n k') := by
  induction hR with
  | inf _ ih =>
    exact Rel.sInf_apply.2 fun S hs ↦ ih S hs fun j ↦ Rel.sInf_apply.1 (hk j) S hs
  | step hS _ =>
    apply step_sb_br_gen
    · rintro ⟨j⟩; exact ⟨⟨p j⟩, hk j⟩
    · rintro ⟨j⟩
      refine ⟨⟨p.symm j⟩, ?_⟩
      change sb Eq _ (k (p.symm j)) (k' j)
      simpa using hk (p.symm j)

private theorem schedule_match_perm {R : Rel (completed E) (completed E)} (hR : Chain (sb Eq) R)
    (ih : ∀ {n} (v w : vec E n) (i : Fin n) (p : Equiv.Perm (Fin n)),
      (∀ j, v j ~ w (p j)) → R (schedule n v (some i)) (schedule n w (some (p i))))
    {n} (v w : vec E n) (i : Fin n) (p : Equiv.Perm (Fin n)) (h : ∀ j, v j ~ w (p j)) :
    ∀ l r, trans l (schedule n v (some i)) r →
      ∃ s, trans l (schedule n w (some (p i))) s ∧ R r s := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    intro l r ht
    have answer {l : SchedLabel E} {a b : completed E}
        (ha : r ~ a) (hb : ∃ s, trans l (schedule (n+1) w (some (p i))) s ∧ s ~ b)
        (hab : R a b) : ∃ s, trans l (schedule (n+1) w (some (p i))) s ∧ R r s := by
      obtain ⟨s, hs, hsb⟩ := hb
      exact ⟨s, hs, sbisim_clos_sb hR _ _ _ _ ha hab (sbisim_symm hsb)⟩
    cases l with
    | tau =>
      obtain ⟨a, ha, hr⟩ := trans_schedule_thread_tau_some ht
      obtain ⟨_, b, hb, hab, rfl⟩ := (sbisim_unfold.1 (h i)).1 _ _ ha
      exact answer hr (trans_thread_schedule_tau hb) (ih _ _ i p (replace_perm p h i hab))
    | obs e x =>
      rcases e with y | f | e
      · cases y; cases x
        rcases trans_schedule_obs_yield_Some ht with ⟨n', hn, ha, hr⟩ | ⟨k, hv, hr⟩
        · subst n
          obtain ⟨_, b, hb, _, rfl⟩ := (sbisim_unfold.1 (h i)).1 _ _ ha
          exact answer hr (trans_thread_schedule_val_SS hb) (brn_perm_chain hR
            (remove_at_permutation p i) fun j ↦ ih _ _ j _ (remove_at_permutation_vectors p i h))
        · have : Inhabited ((yieldE ⊕ₑ forkE ⊕ₑ E).O (.inl ⟨⟩)) := ⟨⟨⟩⟩
          obtain ⟨k', hv', hk⟩ := sbisim_visible (h i) hv
          exact answer hr (visible_yield_trans_schedule hv')
            (brn_perm_chain hR p fun j ↦ ih _ _ j p (replace_perm p h i (hk ⟨⟩)))
      · cases f; cases x
        have : Inhabited ((yieldE ⊕ₑ forkE ⊕ₑ E).O (.inr (.inl ⟨⟩))) := ⟨false⟩
        obtain ⟨k, hv, hr⟩ := trans_schedule_obs_spawn_some ht
        obtain ⟨k', hv', hk⟩ := sbisim_visible (h i) hv
        apply answer hr (visible_fork_trans_schedule hv')
        simpa only [cons_permutation_succ] using ih _ _ i.succ (cons_permutation p)
          (cons_perm p (replace_perm p h i (hk false)) (hk true))
      · have : Inhabited ((yieldE ⊕ₑ forkE ⊕ₑ E).O (.inr (.inr e))) := ⟨x⟩
        obtain ⟨k, hv, hr⟩ := trans_schedule_obs_e_some ht
        obtain ⟨k', hv', hk⟩ := sbisim_visible (h i) hv
        exact answer hr (visible_E_trans_schedule (E := E) (e := e) x hv')
          (ih _ _ i p (replace_perm p h i (hk x)))
    | @val X x =>
      have hn := trans_schedule_val_1 ht
      have hn' : n = 0 := by omega
      subst n
      cases trans_val_invT ht
      cases x
      obtain ⟨_, b, hb, _, rfl⟩ := (sbisim_unfold.1 (h i)).1 _ _ (trans_schedule_thread_val ht)
      cases trans_val_inv ht
      exact ⟨_, trans_thread_schedule_val_1 hb, sb_chain_refl (fun _ ↦ rfl) hR _⟩

theorem schedule_permutation {n} (v₁ v₂ : vec E n) (i : Fin n) (p : Equiv.Perm (Fin n))
    (h : ∀ j, v₁ j ~ v₂ (p j)) : schedule n v₁ (some i) ~ schedule n v₂ (some (p i)) := by
  revert n
  coinduction R hR ih
  intro n v₁ v₂ i p h
  constructor
  · intro l r ht
    obtain ⟨s, hs, hr⟩ := schedule_match_perm hR ih v₁ v₂ i p h l r ht
    exact ⟨l, s, hs, hr, rfl⟩
  · intro l s hs
    have rev j : v₂ j ~ v₁ (p.symm j) := by simpa using sbisim_symm (h (p.symm j))
    obtain ⟨r, hr, hs'⟩ := schedule_match_perm hR ih v₂ v₁ (p i) p.symm rev l s hs
    exact ⟨l, r, by simpa using hr, sb_chain_symm (fun _ _ h ↦ h.symm) hR _ _ hs', rfl⟩

theorem sbisim_schedule {n} {v₁ v₂ : vec E n} (i : Fin n) (h : ∀ j, v₁ j ~ v₂ j) :
    schedule n v₁ (some i) ~ schedule n v₂ (some i) := schedule_permutation v₁ v₂ i (.refl _) h

end Examples.Yield
