/- SPDX-License-Identifier: MIT -/
module

public import Logic.Yield.Mod
public import Logic.Interp.Refine
public import Logic.Interp.State
public import Logic.CTree.Core
public import Logic.Utils.Vectors

/-!
# Guard equivalence, bisimilar pools and guard alignment

Foundation of the scheduler congruence results: equivalence up to finitely many leading guards
(`guard_equ`), pointwise bisimilar / equal / branch-free pools, and the coinductive guard alignment
`galigned`, which implies strong bisimulation (← `CTree/Interp/Yield/SBisim.v`, lines 1-219 and
1140-1448; the scheduler theorems live in `Logic/Yield/SBisimSchedule.lean`).
-/

@[expose] public section
namespace Tisl
open CTree CTree.FixedPoint
open Event (Effect)

/-- Reflexive, symmetric, transitive closure (Rocq `clos_refl_sym_trans`). -/
inductive EqvGen {α : Sort _} (r : α → α → Prop) : α → α → Prop
  | rel {x y} : r x y → EqvGen r x y
  | refl x : EqvGen r x x
  | symm {x y} : EqvGen r x y → EqvGen r y x
  | trans {x y z} : EqvGen r x y → EqvGen r y z → EqvGen r x z

namespace Yield

section GuardEqu
variable {E B : Effect.{u}} {X : Type (max u v)}

/-- Equal observations, or one observed guard away. -/
def guard_step (t u : CTree.{u,v} E B X) : Prop := t.observe = u.observe ∨ t.observe = .guard u

/-- Equivalence closure of `guard_step`: forgets only finitely many leading guards. -/
def guard_equ : CTree.{u,v} E B X → CTree.{u,v} E B X → Prop := EqvGen guard_step

theorem guard_equ_observe (t u : CTree E B X) (h : t.observe = u.observe) : guard_equ t u :=
  .rel (.inl h)

theorem guard_equ_equ (t u : CTree E B X) (h : t = u) : guard_equ t u :=
  guard_equ_observe t u (congrArg CTree.observe h)

theorem guard_equ_left (t u : CTree E B X) (h : guard_equ t u) : guard_equ (.guard t) u :=
  .trans (.rel (.inr rfl)) h

theorem guard_equ_right (t u : CTree E B X) (h : guard_equ t u) : guard_equ t (.guard u) :=
  .trans h (.symm (.rel (.inr rfl)))

theorem guard_equ_sym (t u : CTree E B X) (h : guard_equ t u) : guard_equ u t := .symm h

theorem guard_equ_trans (t u v : CTree E B X) (h₁ : guard_equ t u) (h₂ : guard_equ u v) :
    guard_equ t v := .trans h₁ h₂

/-- Forgetting finitely many leading guards is a strong bisimulation. -/
theorem guard_equ_sbisim (t u : CTree E B X) (h : guard_equ t u) : t ~ u := by
  induction h with
  | @rel _ y h =>
    rcases h with he | hg
    · exact sbisim_of_observe_eq he
    · exact sbisim_trans (sbisim_of_observe_eq (u := .guard y) hg) (sb_guard y)
  | refl => exact sbisim_refl _
  | symm _ ih => exact sbisim_symm ih
  | trans _ _ ih₁ ih₂ => exact sbisim_trans ih₁ ih₂

theorem guard_equ_Equivalence : Equivalence (guard_equ (E := E) (B := B) (X := X)) :=
  ⟨.refl, .symm, .trans⟩

end GuardEqu

/-- One transition of a `~` pair, played from the left. -/
theorem sbisim_trans_l {E B : Effect.{u}} {X : Type (max u v)} (t u t' : CTree.{u,v} E B X)
    (l : Label.{u,v} E)
    (h : t ~ u) (tr : trans l t t') : ∃ u', trans l u u' ∧ t' ~ u' := by
  obtain ⟨_, u', tr', h', rfl⟩ := (sbisim_unfold.1 h).1 l t' tr
  exact ⟨u', tr', h'⟩

/-- Transitions preserve branch freedom. -/
theorem branchfree_trans {E B : Effect.{u}} {X : Type (max u v)} (t u : CTree.{u,v} E B X)
    (l : Label.{u,v} E)
    (hb : BranchFree t) (tr : CTree.trans l t u) : BranchFree u := by
  unfold CTree.trans at tr
  generalize ht : t.observe = T at tr
  induction tr generalizing t with
  | br => rw [branchfree_unfold, ht] at hb; cases hb
  | guard _ ih =>
    rw [branchfree_unfold, ht] at hb
    cases hb with | guard _ h => exact ih _ h rfl
  | step => rw [branchfree_unfold, ht] at hb; cases hb with | step _ h => exact h
  | obs x => rw [branchfree_unfold, ht] at hb; cases hb with | vis _ _ h => exact h x
  | val => exact bf_stuck

section PoolSBisim
variable {E B : Effect.{0}}

/-- Pointwise bisimilar pools. -/
def pool_sbisim {n : Nat} (v1 v2 : Pool E B n) : Prop := ∀ i : Fin n, v1[i] ~ v2[i]

theorem pool_sbisim_sym {n} (v1 v2 : Pool E B n) (h : pool_sbisim v1 v2) : pool_sbisim v2 v1 :=
  fun i => sbisim_symm (h i)

theorem replace_pool_sbisim {n} (v1 v2 : Pool E B n) (i : Fin n) (t1 t2 : Thread E B)
    (hv : pool_sbisim v1 v2) (ht : t1 ~ t2) : pool_sbisim (v1.set i t1) (v2.set i t2) :=
  vector_replace_pointwise (fun a b : Thread E B => a ~ b) v1 v2 i t1 t2 (fun j _ => hv j) ht

theorem remove_pool_sbisim {n} (v1 v2 : Pool E B (n + 1)) (i : Fin (n + 1))
    (hv : pool_sbisim v1 v2) : pool_sbisim (v1.eraseIdx i) (v2.eraseIdx i) :=
  vector_remove_pointwise (fun a b : Thread E B => a ~ b) v1 v2 i (fun j _ => hv j)

theorem cons_pool_sbisim {n} (t1 t2 : Thread E B) (v1 v2 : Pool E B n) (ht : t1 ~ t2)
    (hv : pool_sbisim v1 v2) : pool_sbisim (Vector.cons t1 v1) (Vector.cons t2 v2) :=
  vector_cons_pointwise (fun a b : Thread E B => a ~ b) t1 t2 v1 v2 ht hv

/-- Pointwise equal pools. -/
def pool_equ {n : Nat} (v1 v2 : Pool E B n) : Prop := ∀ i : Fin n, v1[i] = v2[i]

theorem replace_pool_equ {n} (v1 v2 : Pool E B n) (i : Fin n) (t1 t2 : Thread E B)
    (hv : pool_equ v1 v2) (ht : t1 = t2) : pool_equ (v1.set i t1) (v2.set i t2) :=
  vector_replace_pointwise (fun a b : Thread E B => a = b) v1 v2 i t1 t2 (fun j _ => hv j) ht

theorem remove_pool_equ {n} (v1 v2 : Pool E B (n + 1)) (i : Fin (n + 1)) (hv : pool_equ v1 v2) :
    pool_equ (v1.eraseIdx i) (v2.eraseIdx i) :=
  vector_remove_pointwise (fun a b : Thread E B => a = b) v1 v2 i (fun j _ => hv j)

theorem cons_pool_equ {n} (t1 t2 : Thread E B) (v1 v2 : Pool E B n) (ht : t1 = t2)
    (hv : pool_equ v1 v2) : pool_equ (Vector.cons t1 v1) (Vector.cons t2 v2) :=
  vector_cons_pointwise (fun a b : Thread E B => a = b) t1 t2 v1 v2 ht hv

/-- No hidden branch in any thread: the scheduler is a `~`-congruence only on such pools. -/
def pool_branchfree {n : Nat} (v : Pool E B n) : Prop := ∀ i : Fin n, BranchFree v[i]

theorem pool_branchfree_replace {n} (v : Pool E B n) (i : Fin n) (t : Thread E B)
    (hv : pool_branchfree v) (ht : BranchFree t) : pool_branchfree (v.set i t) :=
  vector_replace_pointwise (fun a _ : Thread E B => BranchFree a) v v i t t (fun j _ => hv j) ht

theorem pool_branchfree_step {n : Nat} (v : Pool E B n) (i : Fin n)
    (l : Label (yieldE ⊕ₑ forkE ⊕ₑ E)) (u : Thread E B)
    (hv : pool_branchfree v) (ht : CTree.trans l v[i] u) : pool_branchfree (v.set i u) :=
  pool_branchfree_replace v i u hv (branchfree_trans _ _ _ (hv i) ht)

theorem pool_branchfree_remove {n} (v : Pool E B (n + 1)) (i : Fin (n + 1))
    (hv : pool_branchfree v) : pool_branchfree (v.eraseIdx i) :=
  vector_remove_pointwise (fun a _ : Thread E B => BranchFree a) v v i (fun j _ => hv j)

theorem pool_branchfree_cons {n} (t : Thread E B) (v : Pool E B n) (ht : BranchFree t)
    (hv : pool_branchfree v) : pool_branchfree (Vector.cons t v) :=
  vector_cons_pointwise (fun a _ : Thread E B => BranchFree a) t t v v ht hv

end PoolSBisim

section SchedulerTransitions
variable {E B : Effect.{0}} [Bn -< B] (sch : Scheduler)

/-- `m+1` alternatives are bisimilar to an `(m+1)`-ary hidden branch. -/
theorem br_alts_brn [LawfulSubeffect Bn B] {F : Effect.{0}} {X : Type v} (m : Nat)
    (k : Fin (m + 1) → CTree.{0,v} F B X) : br_alts m k ~ CTree.brn (m + 1) k := by
  cases m with
  | succ m => exact sbisim_refl _
  | zero =>
    obtain ⟨y, -⟩ := LawfulSubeffect.map_surj (E₁ := Bn) (E₂ := B) (⟨1⟩ : ULift Nat)
      (⟨0⟩ : ULift (Fin 1))
    refine sbisim_symm (sb_br_l _ y _ _ fun x => ?_)
    show k (ULift.down _) ~ k 0
    rw [fin1_eq (ULift.down _)]
    exact sbisim_refl _

theorem schedule_policy_select_bisim [LawfulSubeffect Bn B] (n : Nat) (v : Pool E B (n + 1))
    (st : sch.sched_state) :
    schedule_policy sch (n + 1) v none st ~
      CTree.brn (sch.sched_arity n st + 1) fun a =>
        .vis (.inr (slot_index (sch.sched_pick n st a).1))
          fun _ => schedule_policy sch (n + 1) v (some (sch.sched_pick n st a).1)
            (sch.sched_pick n st a).2 := by
  refine sbisim_trans (sbisim_of_observe_eq (schedule_policy_no_focus_nonempty sch n v st)) ?_
  refine sbisim_trans (br_alts_sbisim _ fun a => sb_vis _ fun _ => sb_guard _) (br_alts_brn _ _)

theorem schedule_policy_pool_proper (n : Nat) (v w : Pool E B n) (focus : Option (Fin n))
    (st : sch.sched_state) (hvw : pool_equ v w) :
    schedule_policy sch n v focus st = schedule_policy sch n w focus st := by
  rw [Vector.ext fun i h => hvw ⟨i, h⟩]

end SchedulerTransitions

section Guards
variable {E B : Effect.{u}} {X : Type (max u v)}

theorem guards_add (n m : Nat) (t : CTree E B X) : guards (n + m) t = guards n (guards m t) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.add_right_comm]; simp [ih]

theorem guards_guard (n : Nat) (t : CTree E B X) : guards n (.guard t) = guards (n + 1) t := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [guards_succ] at ih ⊢; rw [ih]

theorem guards_trans (n : Nat) {l : Label E} {t u : CTree E B X} (h : trans l t u) :
    trans l (guards n t) u := by
  induction n with
  | zero => exact h
  | succ n ih => exact trans_guard ih

/-- Guard prefixes are cancellative. -/
theorem guards_cancel : ∀ (b c : Nat) (x y : CTree E B X), guards b x = guards c y →
    (∃ d, x = guards d y ∧ c = b + d) ∨ (∃ d, y = guards d x ∧ b = c + d) := by
  intro b
  induction b with
  | zero => intro c x y h; exact .inl ⟨c, h, by simp⟩
  | succ b ih =>
    intro c x y h
    cases c with
    | zero => exact .inr ⟨b + 1, h.symm, by omega⟩
    | succ c =>
      simp only [guards_succ, guard_eq_guard_iff] at h
      rcases ih c x y h with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
      · exact .inl ⟨d, hd, by omega⟩
      · exact .inr ⟨d, hd, by omega⟩

/-- Forgetting finite guard prefixes leaves endpoints with identical observations. -/
theorem guard_equ_guards (t u : CTree.{u,v} E B X) (h : guard_equ t u) :
    ∃ a b p q, GuardPath a t p ∧ GuardPath b u q ∧ p.observe = q.observe := by
  induction h with
  | rel h =>
    rcases h with h | h
    · exact ⟨0, 0, _, _, .nil _, .nil _, h⟩
    · exact ⟨1, 0, _, _, .cons h (.nil _), .nil _, rfl⟩
  | refl _ => exact ⟨0, 0, _, _, .nil _, .nil _, rfl⟩
  | symm _ ih =>
    obtain ⟨a, b, p, q, hp, hq, he⟩ := ih
    exact ⟨b, a, q, p, hq, hp, he.symm⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨a, b, p, q, hp, hq, e₁⟩ := ih₁
    obtain ⟨c, d, r, s, hr, hs, e₂⟩ := ih₂
    rcases hq.compare hr with ⟨k, hqr⟩ | ⟨k, hrq⟩
    · obtain ⟨p', hpp, e⟩ := hqr.transfer e₁.symm
      exact ⟨a+k, d, p', s, hp.append hpp, hs, e.symm.trans e₂⟩
    · obtain ⟨s', hss, e⟩ := hrq.transfer e₂
      exact ⟨a, d+k, p, s', hp, hs.append hss, e₁.trans e⟩

end Guards

section GuardAlignment
variable {E B : Effect.{u}} {X : Type (max u v)}

/-- One round of guard alignment: every node agrees after finitely many guards on each side; a
pure guard round consumes at least one guard on both sides (Rocq `galignF`). -/
inductive GalignF (R : Rel (CTree.{u,v} E B X) (CTree.{u,v} E B X)) :
    Rel (CTree.{u,v} E B X) (CTree.{u,v} E B X)
  | guard {t u} (n m : Nat) (t' u' : CTree E B X) :
      GuardPrefix (n + 1) t t' → GuardPrefix (m + 1) u u' → R t' u' → GalignF R t u
  | ret {t u} (n m : Nat) (r : X) :
      GuardPrefix n t (.ret r) → GuardPrefix m u (.ret r) → GalignF R t u
  | br {t u} (n m : Nat) (c : B.I) (k k' : B.O c → CTree E B X) :
      GuardPrefix n t (.br c k) → GuardPrefix m u (.br c k') → (∀ i, R (k i) (k' i)) → GalignF R t u
  | vis {t u} (n m : Nat) (e : E.I) (k k' : E.O e → CTree E B X) :
      GuardPrefix n t (.vis e k) → GuardPrefix m u (.vis e k') → (∀ x, R (k x) (k' x)) →
      GalignF R t u
  | stuck {t u} (n m : Nat) : GuardPrefix n t .stuck → GuardPrefix m u .stuck → GalignF R t u
  | step {t u} (n m : Nat) (t' u' : CTree E B X) :
      GuardPrefix n t (.step t') → GuardPrefix m u (.step u') → R t' u' → GalignF R t u

/-- The functor of `galigned`. -/
def galignF : Rel (CTree.{u,v} E B X) (CTree.{u,v} E B X) →o Rel (CTree.{u,v} E B X) (CTree.{u,v} E B X) where
  toFun := GalignF
  monotone' _ _ h _ _
    | .guard n m t' u' ht hu hR => .guard n m t' u' ht hu (h _ _ hR)
    | .ret n m r ht hu => .ret n m r ht hu
    | .br n m c k k' ht hu hR => .br n m c k k' ht hu fun i => h _ _ (hR i)
    | .vis n m e k k' ht hu hR => .vis n m e k k' ht hu fun x => h _ _ (hR x)
    | .stuck n m ht hu => .stuck n m ht hu
    | .step n m t' u' ht hu hR => .step n m t' u' ht hu (h _ _ hR)

/-- Alignment up to finitely many leading guards (Rocq coinductive `galigned`). It implies `~`. -/
def galigned : Rel (CTree.{u,v} E B X) (CTree.{u,v} E B X) := (galignF (E := E) (B := B) (X := X)).gfp

theorem galigned_unfold {t u : CTree E B X} : galigned t u ↔ GalignF galigned t u :=
  ⟨fun h => gfp_pfp (b := galignF) t u h, fun h => b_chain (gfp_chain galignF) t u h⟩

/-- Coinduction principle for guard alignment. -/
theorem galigned_coind (R : Rel (CTree E B X) (CTree E B X)) (h : ∀ t u, R t u → GalignF R t u)
    (t u : CTree E B X) (hR : R t u) : galigned t u :=
  le_gfp (b := galignF) (x := R) h t u hR

theorem galign_guard {t u : CTree E B X} (n m : Nat) (t' u' : CTree E B X)
    (ht : GuardPrefix (n + 1) t t') (hu : GuardPrefix (m + 1) u u') (h : galigned t' u') :
    galigned t u := galigned_unfold.2 (.guard n m t' u' ht hu h)

theorem galign_ret {t u : CTree E B X} (n m : Nat) (r : X) (ht : GuardPrefix n t (.ret r))
    (hu : GuardPrefix m u (.ret r)) : galigned t u := galigned_unfold.2 (.ret n m r ht hu)

theorem galign_br {t u : CTree E B X} (n m : Nat) (c : B.I) (k k' : B.O c → CTree E B X)
    (ht : GuardPrefix n t (.br c k)) (hu : GuardPrefix m u (.br c k')) (h : ∀ i, galigned (k i) (k' i)) :
    galigned t u := galigned_unfold.2 (.br n m c k k' ht hu h)

theorem galign_vis {t u : CTree E B X} (n m : Nat) (e : E.I) (k k' : E.O e → CTree E B X)
    (ht : GuardPrefix n t (.vis e k)) (hu : GuardPrefix m u (.vis e k'))
    (h : ∀ x, galigned (k x) (k' x)) : galigned t u := galigned_unfold.2 (.vis n m e k k' ht hu h)

theorem galign_stuck {t u : CTree E B X} (n m : Nat) (ht : GuardPrefix n t .stuck)
    (hu : GuardPrefix m u .stuck) : galigned t u := galigned_unfold.2 (.stuck n m ht hu)

theorem galign_step {t u : CTree E B X} (n m : Nat) (t' u' : CTree E B X)
    (ht : GuardPrefix n t (.step t')) (hu : GuardPrefix m u (.step u')) (h : galigned t' u') :
    galigned t u := galigned_unfold.2 (.step n m t' u' ht hu h)

theorem galigned_observe_eq {t u a b : CTree E B X} (ht : t.observe = a.observe)
    (hu : u.observe = b.observe) (h : galigned t u) : galigned a b := by
  have rebase {n} {x y z : CTree E B X} (e : x.observe = y.observe) (p : GuardPrefix n x z) :
      GuardPrefix n y z := by
    simpa only [Nat.zero_add] using (GuardPrefix.of_observe e.symm).append p
  apply galigned_unfold.2
  cases galigned_unfold.1 h with
  | guard n m t' u' et eu ha => exact .guard n m t' u' (rebase ht et) (rebase hu eu) ha
  | ret n m r et eu => exact .ret n m r (rebase ht et) (rebase hu eu)
  | br n m c k k' et eu ha => exact .br n m c k k' (rebase ht et) (rebase hu eu) ha
  | vis n m e k k' et eu ha => exact .vis n m e k k' (rebase ht et) (rebase hu eu) ha
  | stuck n m et eu => exact .stuck n m (rebase ht et) (rebase hu eu)
  | step n m t' u' et eu ha => exact .step n m t' u' (rebase ht et) (rebase hu eu) ha

theorem galigned_sym (t u : CTree E B X) (h : galigned t u) : galigned u t := by
  refine galigned_coind (fun u t => galigned t u) ?_ u t h
  intro u t h
  match galigned_unfold.1 h with
  | .guard n m t' u' ht hu h => exact .guard m n u' t' hu ht h
  | .ret n m r ht hu => exact .ret m n r hu ht
  | .br n m c k k' ht hu h => exact .br m n c k' k hu ht h
  | .vis n m e k k' ht hu h => exact .vis m n e k' k hu ht h
  | .stuck n m ht hu => exact .stuck m n hu ht
  | .step n m t' u' ht hu h => exact .step m n u' t' hu ht h

theorem galigned_stuck : galigned (.stuck : CTree.{u,v} E B X) .stuck :=
  galign_stuck 0 0 (.refl _) (.refl _)

theorem galigned_refl (t : CTree E B X) : galigned t t := by
  refine galigned_coind (fun a b => a = b) ?_ t t rfl
  rintro t _ rfl
  cases et : t.observe with
  | ret r => exact .ret 0 0 r (.of_observe et) (.of_observe et)
  | stuck => exact .stuck 0 0 (.of_observe et) (.of_observe et)
  | step s => exact .step 0 0 s s (.of_observe et) (.of_observe et) rfl
  | guard g => exact .guard 0 0 g g (.cons et (.refl _)) (.cons et (.refl _)) rfl
  | vis e k => exact .vis 0 0 e k k (.of_observe et) (.of_observe et) fun _ => rfl
  | br c k => exact .br 0 0 c k k (.of_observe et) (.of_observe et) fun _ => rfl

private theorem peel {n} {t q z : CTree.{u,v} E B X} (p : GuardPrefix (n+1) t z)
    (h : t.observe = .guard q) : GuardPrefix n q z := by
  obtain ⟨r, hr, tail⟩ := GuardPrefix.succ_iff.1 p
  cases CTreeF.guard.inj (h.symm.trans hr)
  exact tail

/-- Replay the given finite transition, consuming only its actual observed layers. -/
theorem galigned_match {l : Label.{u,v} E} {T : CTreeF.{u,v,_} E B X (CTree.{u,v} E B X)}
    {next : CTree.{u,v} E B X} (tr : Trans_ l T next) :
    ∀ t u, t.observe = T → galigned t u → ∃ u', trans l u u' ∧ galigned next u' := by
  induction tr <;> intro t u ht h
  case guard ih =>
    rcases galigned_unfold.1 h with ⟨n,m,t',u',et,eu,ha⟩ | ⟨n,m,r,et,eu⟩ |
      ⟨n,m,c,k,k',et,eu,ha⟩ | ⟨n,m,e,k,k',et,eu,ha⟩ | ⟨n,m,et,eu⟩ | ⟨n,m,t',u',et,eu,ha⟩
    · have tail := peel et ht
      cases n with
      | zero =>
        obtain ⟨v, hv, hn⟩ := ih _ u' rfl
          (galigned_observe_eq (GuardPrefix.zero_iff.1 tail).symm rfl ha)
        exact ⟨v, eu.trans_iff.2 hv, hn⟩
      | succ n => exact ih _ u rfl (galign_guard n m _ _ tail eu ha)
    all_goals
      cases n with
      | zero => cases ht.symm.trans (GuardPrefix.zero_iff.1 et)
      | succ n =>
        have tail := peel et ht
        apply ih _ u rfl
        first
        | exact galign_ret n m _ tail eu
        | exact galign_br n m _ _ _ tail eu ha
        | exact galign_vis n m _ _ _ tail eu ha
        | exact galign_stuck n m tail eu
        | exact galign_step n m _ _ tail eu ha
  all_goals
    rcases galigned_unfold.1 h with ⟨n,m,t',u',et,eu,ha⟩ | ⟨n,m,r,et,eu⟩ |
      ⟨n,m,c,k,k',et,eu,ha⟩ | ⟨n,m,e,k,k',et,eu,ha⟩ | ⟨n,m,et,eu⟩ | ⟨n,m,t',u',et,eu,ha⟩
    · obtain ⟨_, hg, _⟩ := GuardPrefix.succ_iff.1 et
      cases ht.symm.trans hg
    all_goals
      cases n
      case succ n =>
        obtain ⟨_, hg, _⟩ := GuardPrefix.succ_iff.1 et
        cases ht.symm.trans hg
      cases ht.symm.trans (GuardPrefix.zero_iff.1 et)
  case br.br.zero.refl x _ _ _ _ ih =>
    obtain ⟨v, hv, hn⟩ := ih _ _ rfl (ha x)
    exact ⟨v, eu.trans_iff.2 (trans_br x hv), hn⟩
  case step.step.zero.refl => exact ⟨_, eu.trans_iff.2 (trans_step _), ha⟩
  case obs.vis.zero.refl x => exact ⟨_, eu.trans_iff.2 (trans_vis x _), ha x⟩
  case val.ret.zero.refl => exact ⟨_, eu.trans_iff.2 (trans_ret _), galigned_stuck⟩

theorem galigned_trans (t u next : CTree.{u,v} E B X) (l : Label.{u,v} E) (h : galigned t u)
    (tr : trans l t next) : ∃ other, trans l u other ∧ galigned next other :=
  galigned_match tr t u rfl h

theorem galigned_sbisim (t u : CTree E B X) (h : galigned t u) : t ~ u := by
  refine le_gfp (b := sb Eq) (x := galigned) (fun t u h => ⟨?_, ?_⟩) t u h
  · intro l next tr
    obtain ⟨other, tr', ha⟩ := galigned_trans t u next l h tr
    exact ⟨l, other, tr', ha, rfl⟩
  · intro l next tr
    obtain ⟨other, tr', ha⟩ := galigned_trans u t next l (galigned_sym t u h) tr
    exact ⟨l, other, tr', galigned_sym _ _ ha, rfl⟩

end GuardAlignment

theorem guards_shift {E B : Effect.{u}} {X : Type (max u v)} (n a : Nat) (t : CTree.{u,v} E B X) :
    guards n (guards (a + 1) t) = guards (n + a + 1) t :=
  (guards_add n (a + 1) t).symm

end Yield
end Tisl
