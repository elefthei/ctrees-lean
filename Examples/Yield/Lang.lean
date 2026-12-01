/- SPDX-License-Identifier: MIT -/
module

public import Examples.Yield.Par

/-! Imp with yield, fork, and shared memory (← `Yield/Lang.v`). -/

@[expose] public section
namespace Examples.Yield
open Event CTree

abbrev var := String
abbrev value := Nat

inductive expr where
  | Var (x : var)
  | Lit (v : value)
  | Plus (a b : expr)
  | Minus (a b : expr)
  | Mult (a b : expr)

inductive stmt where
  | Assign (x : var) (e : expr)
  | Seq (a b : stmt)
  | If (i : expr) (t e : stmt)
  | While (t : expr) (b : stmt)
  | Fork (a b : stmt)
  | Skip
  | YieldS

inductive MemOp where
  | rd (x : var)
  | wr (x : var) (v : value)

@[implicit_reducible] def MemE : Effect.{0} :=
  ⟨MemOp, fun | .rd _ => value | .wr _ _ => PUnit⟩

abbrev E := yieldE ⊕ₑ forkE ⊕ₑ MemE

def is_true (v : value) : Bool := v != 0

def «while» (step : CTree.{0,0} E voidE (PUnit ⊕ PUnit)) : thread MemE :=
  .iter ⟨⟩ fun _ ↦ step

def denote_expr : expr → CTree.{0,0} E voidE value
  | .Var x => do
    let v ← CTree.trigger' MemE (.rd x)
    let _ ← CTree.trigger' yieldE ⟨⟩
    return v
  | .Lit v => pure v
  | .Plus a b => return (← denote_expr a) + (← denote_expr b)
  | .Minus a b => return (← denote_expr a) - (← denote_expr b)
  | .Mult a b => return (← denote_expr a) * (← denote_expr b)

def denote_imp : stmt → thread MemE
  | .Assign x e => do let v ← denote_expr e; CTree.trigger' MemE (.wr x v)
  | .Seq a b => denote_imp a >>= fun _ ↦ denote_imp b
  | .If i t e => do if is_true (← denote_expr i) then denote_imp t else denote_imp e
  | .While t b => «while» do
    if is_true (← denote_expr t) then
      let _ ← denote_imp b
      return .inl ⟨⟩
    else return .inr ⟨⟩
  | .Fork a b => do
    match (← CTree.trigger' forkE ⟨⟩ : Bool) with
    | true => denote_imp a
    | false => denote_imp b
  | .Skip => pure ⟨⟩
  | .YieldS => CTree.trigger' yieldE ⟨⟩

def interp_concurrency (t : stmt) : completed MemE := schedule 1 (fun _ ↦ denote_imp t) (some 0)

def handle_spawn : Handler (yieldE ⊕ₑ spawnE ⊕ₑ MemE) (CTree.{0,0} (yieldE ⊕ₑ MemE) Bn)
  | .inl y => CTree.trigger' yieldE y
  | .inr (.inl _) => pure ⟨⟩
  | .inr (.inr m) => CTree.trigger' MemE m

def interp_spawn (t : completed MemE) : CTree.{0,1} (yieldE ⊕ₑ MemE) Bn PUnit.{2} :=
  interpL handle_spawn t

def handle_yield : Handler (yieldE ⊕ₑ MemE) (CTree.{0,0} MemE Bn)
  | .inl _ => pure ⟨⟩
  | .inr m => CTree.trigger m

def interp_yield (t : CTree.{0,1} (yieldE ⊕ₑ MemE) Bn PUnit.{2}) :
    CTree.{0,1} MemE Bn PUnit.{2} :=
  interpL handle_yield t

abbrev env := List (var × value)

def lookup_default (x : var) (d : value) (s : env) : value := (s.lookup x).getD d

def alist_add (x : var) (v : value) (s : env) : env := (x, v) :: s.filter (·.1 != x)

def handle_state : Handler MemE (StateT env (CTree.{0,0} voidE Bn))
  | .rd x => fun s ↦ pure (lookup_default x 0 s, s)
  | .wr x v => fun s ↦ pure (⟨⟩, alist_add x v s)

def interp_imp (t : stmt) (s : env) : CTree.{0,1} voidE Bn (PUnit.{2} × env) :=
  interp_stateL handle_state (interp_yield (interp_spawn (interp_concurrency t))) s

theorem handle_spawn_is_simple : ∀ e, is_simple (handle_spawn e) := by
  rintro (y | (_ | m))
  · exact is_simple_trigger' yieldE _
  · exact is_simple_ret _
  · exact is_simple_trigger' MemE _

theorem handle_yield_is_simple : ∀ e, is_simple (handle_yield e) := by
  rintro (_ | m)
  · exact is_simple_ret _
  · exact is_simple_trigger _

theorem handle_state_is_simple : ∀ e s, is_simple (handle_state e s) := by
  intro e s
  cases e <;> exact is_simple_ret _

private theorem schedule_unfold {F : Effect.{0}} {n} (v : vec F n) (i : Option (Fin n)) :
    schedule n v i ~ (schedule_match ⟨n, v, i⟩ >>= CTree.iterK schedule_match) :=
  sbisim_of_head_eq (head_schedule n v i)

local notation "spawn; " t:65 => CTree.vis (Sum.inr (Sum.inl PUnit.unit)) (fun _ ↦ t)
local notation "yield; " t:65 => CTree.vis (Sum.inl PUnit.unit) (fun _ ↦ t)
local notation "br₁ " t:max => CTree.brn 1 (fun _ ↦ t)

private theorem schedule_none {F : Effect.{0}} {n} (v : vec F (n+1)) :
    schedule (n+1) v none ~ yield; (CTree.brn (n+1) fun i ↦ schedule (n+1) v (some i)) := by
  apply sbisim_trans (schedule_unfold v none)
  apply sb_vis
  intro _
  apply sbisim_br_id
  intro _
  exact sb_guard _

private theorem schedule_pool_eq {F : Effect.{0}} {n} {v w : vec F n} {i : Option (Fin n)}
    (h : ∀ j, v j = w j) : schedule n v i ~ schedule n w i := by
  rw [funext h]
  exact sbisim_refl _

private theorem resume_one {F : Effect.{0}} (v : vec F 1) (t : thread F) (h : v 0 = t) :
    schedule 1 v none ~ yield; (CTree.brn 1 fun _ ↦ schedule 1 (fun _ ↦ t) (some 0)) := by
  apply sbisim_trans (schedule_none _)
  apply sb_vis
  intro _
  apply sbisim_br_id
  rintro ⟨i⟩
  rw [Fin.eq_zero i]
  apply schedule_pool_eq
  exact Fin.forall_fin_one.mpr h

theorem schedule_forks_equ (t1 t2 : stmt) :
    schedule 1 (fun _ ↦ denote_imp (.Fork t1 (.Fork t2 .Skip))) (some 0) ~
      spawn; spawn; CTree.guard
        (schedule 2 (cons_vec (denote_imp t2) (fun _ ↦ denote_imp t1)) none) := by
  apply sbisim_trans (schedule_unfold _ _)
  apply sb_vis
  intro _
  apply sbisim_guard_l
  apply sbisim_trans (schedule_unfold _ _)
  apply sb_vis
  intro _
  apply sbisim_guard_l
  apply sbisim_trans (schedule_unfold _ _)
  apply sbisim_guard
  apply schedule_pool_eq
  exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩

def p : Equiv.Perm (Fin 2) := Equiv.swap 0 1

theorem schedule_order (t1 t1' t2 t2' : thread MemE) (h1 : t1 ~ t1') (h2 : t2 ~ t2') :
    CTree.brS (B := Bn) ⟨2⟩ (fun i ↦ schedule 2 (cons_vec t1 fun _ ↦ t2) (some i.down)) ~
    CTree.brS (B := Bn) ⟨2⟩ (fun i ↦ schedule 2 (cons_vec t2' fun _ ↦ t1') (some i.down)) := by
  have swapped (i : Fin 2) : schedule 2 (cons_vec t1 fun _ ↦ t2) (some i) ~
      schedule 2 (cons_vec t2' fun _ ↦ t1') (some (p i)) :=
    schedule_permutation _ _ i p (Fin.forall_fin_two.mpr ⟨h1, h2⟩)
  apply sbisim_brS _ _ _ _ rfl
  · rintro ⟨i⟩
    exact ⟨⟨p i⟩, swapped i⟩
  · rintro ⟨i⟩
    have h := swapped (p i)
    rw [show p (p i) = i from Equiv.swap_apply_self 0 1 i] at h
    exact ⟨⟨p i⟩, h⟩

theorem schedule_order' (t1 t1' t2 t2' : thread MemE) (h1 : t1 ~ t1') (h2 : t2 ~ t2') :
    (CTree.brn 2 fun i ↦ schedule 2 (cons_vec t1 fun _ ↦ t2) (some i)) ~
      CTree.brn 2 fun i ↦ schedule 2 (cons_vec t2' fun _ ↦ t1') (some i) := by
  obtain ⟨hl, hr⟩ := sbisim_brS_inv (schedule_order t1 t1' t2 t2' h1 h2)
  exact sbisim_br _ _ _ _ hl hr

theorem schedule_order'' (t1 t1' t2 t2' : thread MemE) (h1 : t1 ~ t1') (h2 : t2 ~ t2') :
    schedule 2 (cons_vec t1 fun _ ↦ t2) none ~ schedule 2 (cons_vec t2' fun _ ↦ t1') none := by
  apply sbisim_trans (schedule_none _)
  apply sbisim_trans _ (sbisim_symm (schedule_none _))
  exact sb_vis _ fun _ ↦ schedule_order' _ _ _ _ h1 h2

private theorem forks_congr {a a' b b'} (ha : denote_imp a ~ denote_imp a')
    (hb : denote_imp b ~ denote_imp b') :
    interp_concurrency (.Fork a (.Fork b .Skip)) ~
      interp_concurrency (.Fork b' (.Fork a' .Skip)) := by
  apply sbisim_trans (schedule_forks_equ _ _)
  apply sbisim_trans _ (sbisim_symm (schedule_forks_equ _ _))
  exact sb_vis _ fun _ ↦ sb_vis _ fun _ ↦ sbisim_guard (schedule_order'' _ _ _ _ hb ha)

theorem commut_forks (s1 s2 : stmt) :
    interp_concurrency (.Fork s1 (.Fork s2 .Skip)) ~
      interp_concurrency (.Fork s2 (.Fork s1 .Skip)) :=
  forks_congr (sbisim_refl _) (sbisim_refl _)

theorem fork_skip_equ (s : stmt) :
    interp_concurrency (.Fork s .Skip) ~
      spawn; (CTree.guard (yield; br₁ (interp_concurrency s))) := by
  apply sbisim_trans (schedule_unfold _ _)
  apply sb_vis
  intro _
  apply sbisim_guard_l
  apply sbisim_trans (schedule_unfold _ _)
  apply sbisim_guard
  exact resume_one _ _ rfl

theorem yield_equ (s : stmt) :
    interp_concurrency (.Seq .YieldS s) ~
      CTree.guard (yield; br₁ (interp_concurrency s)) := by
  apply sbisim_trans (schedule_unfold _ _)
  apply sbisim_guard
  exact resume_one _ _ rfl

theorem br1_guard {F : Effect.{0}} {X : Type 1} (t : CTree.{0,1} F Bn X) :
    CTree.brn 1 (fun _ ↦ t) ~ .guard t :=
  sbisim_br_l _ _ _ ⟨0⟩ fun _ ↦ sbisim_symm (sb_guard t)

private theorem spawn_congr {t u : completed MemE} (h : t ~ u) : interp_spawn t ~ interp_spawn u :=
  interpL_sbisim_eq (h := handle_spawn) handle_spawn_is_simple h

private theorem yield_congr {t u : CTree.{0,1} (yieldE ⊕ₑ MemE) Bn PUnit.{2}} (h : t ~ u) :
    interp_yield t ~ interp_yield u :=
  interpL_sbisim_eq (h := handle_yield) handle_yield_is_simple h

theorem fork_skip_yield (s : stmt) :
    interp_spawn (interp_concurrency (.Seq .YieldS s)) ~
      interp_spawn (interp_concurrency (.Fork s .Skip)) := by
  apply sbisim_trans (spawn_congr (yield_equ s))
  apply sbisim_trans _ (sbisim_symm (spawn_congr (fork_skip_equ s)))
  exact sbisim_symm (sb_guard _)

private theorem skip_yield (s : stmt) :
    interp_yield (interp_spawn (interp_concurrency (.Seq .YieldS s))) ~
      interp_yield (interp_spawn (interp_concurrency s)) := by
  apply sbisim_trans (yield_congr (spawn_congr (yield_equ s)))
  have erase : (CTree.guard (yield; br₁ (interp_concurrency s))) ~
      (yield; interp_concurrency s) :=
    sbisim_guard_l (sb_vis _ fun _ ↦ sbisim_trans (br1_guard _) (sb_guard _))
  apply sbisim_trans (yield_congr (spawn_congr erase))
  exact sbisim_guard_l (sb_guard _)

theorem yield_yield_fork (s : stmt) :
    interp_yield (interp_spawn (interp_concurrency (.Seq .YieldS (.Seq .YieldS s)))) ~
      interp_yield (interp_spawn (interp_concurrency (.Fork s .Skip))) :=
  sbisim_trans (skip_yield _) (yield_congr (fork_skip_yield s))

theorem spawn_skip (s : stmt) :
    interp_yield (interp_spawn (interp_concurrency (.Fork s .Skip))) ~
      interp_yield (interp_spawn (interp_concurrency s)) :=
  sbisim_trans (sbisim_symm (yield_congr (fork_skip_yield s))) (skip_yield s)

theorem while_true_unfold_sbisim (s : stmt) :
    denote_imp (.While (.Lit 1) s) ~ (denote_imp s >>= fun _ ↦ denote_imp (.While (.Lit 1) s)) := by
  apply sbisim_trans sbisim_iter_unfold
  change ((denote_imp s >>= fun _ ↦ pure (Sum.inl PUnit.unit)) >>= _) ~ _
  rw [CTree.bind_assoc]
  exact sbisim_bind_eq _ fun _ ↦ sb_guard _

theorem commut_forks_unfold (s : stmt) :
    interp_concurrency (.Fork (.While (.Lit 1) .YieldS) (.Fork s .Skip)) ~
      interp_concurrency (.Fork s (.Fork (.Seq .YieldS (.While (.Lit 1) .YieldS)) .Skip)) :=
  forks_congr (while_true_unfold_sbisim _) (sbisim_refl _)

local notation "writeX " n:max "; " t:65 =>
  CTree.vis (Sum.inr (Sum.inr (MemOp.wr "x" n))) (fun _ ↦ t)

theorem assign_equ : interp_concurrency (.Assign "x" (.Lit 2)) ~
    (writeX 2; (CTree.guard (pure PUnit.unit)) : completed MemE) := by
  apply sbisim_trans (schedule_unfold _ _)
  apply sb_vis
  rintro ⟨⟩
  apply sbisim_guard_l
  apply sbisim_trans (schedule_unfold _ _)
  apply sbisim_guard
  apply sbisim_trans (schedule_unfold _ _)
  exact sbisim_refl _

theorem fork_assign_assign_equ :
    interp_concurrency (.Fork (.Assign "x" (.Lit 2)) (.Assign "x" (.Lit 1))) ~
      (spawn; writeX 1; CTree.guard (yield; br₁ (writeX 2; CTree.guard (pure PUnit.unit))) :
        completed MemE) := by
  apply sbisim_trans (schedule_unfold _ _)
  apply sb_vis
  intro _
  apply sbisim_guard_l
  apply sbisim_trans (schedule_unfold _ _)
  apply sb_vis
  rintro ⟨⟩
  apply sbisim_guard_l
  apply sbisim_trans (schedule_unfold _ _)
  apply sbisim_guard
  apply sbisim_trans (resume_one _ (denote_imp (.Assign "x" (.Lit 2))) rfl)
  exact sb_vis _ fun _ ↦ sbisim_br_id _ _ _ fun _ ↦ assign_equ

theorem alist_add_alist_add (k : var) (v v' : value) (l : env) :
    alist_add k v (alist_add k v' l) = alist_add k v l := by
  simp [alist_add, List.filter_filter]

theorem interp_fork_assign_assign (s : env) :
    interp_imp (.Fork (.Assign "x" (.Lit 2)) (.Assign "x" (.Lit 1))) s ~
      interp_imp (.Assign "x" (.Lit 2)) s := by
  apply sbisim_trans (interp_stateL_sbisim_eq (h := handle_state) handle_state_is_simple
    (yield_congr (spawn_congr fork_assign_assign_equ)) s)
  apply sbisim_trans _ (sbisim_symm (interp_stateL_sbisim_eq (h := handle_state)
    handle_state_is_simple (yield_congr (spawn_congr assign_equ)) s))
  repeat apply sbisim_guard_l
  repeat apply sbisim_guard_r
  apply sbisim_br_l (C := Bn) ⟨1⟩ _ _ ⟨0⟩
  intro _
  repeat apply sbisim_guard_l
  change (CTree.ret (PUnit.unit, alist_add "x" 2 (alist_add "x" 1 s))) ~
    CTree.ret (PUnit.unit, alist_add "x" 2 s)
  rw [alist_add_alist_add]
  exact sbisim_refl _

end Examples.Yield
