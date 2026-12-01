/- SPDX-License-Identifier: MIT -/
module

public import CTree.Interp.FoldStateT
public import CTree.Misc.Pure

/-! Imp with nondeterministic branching and a memory handler (← `ImpBr/ImpBr.v`). -/

@[expose] public section
namespace Examples.ImpBr
open CTree Event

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
  | Branch (a b : stmt)
  | Skip
  | Block

inductive MemOp where
  | rd (x : var)
  | wr (x : var) (v : value)

@[implicit_reducible] def MemE : Effect.{0} :=
  ⟨MemOp, fun | .rd _ => value | .wr _ _ => PUnit⟩

abbrev computation := CTree.{0,0} MemE B2

def denote_expr : expr → computation value
  | .Var x => CTree.trigger (E := MemE) (.rd x)
  | .Lit v => pure v
  | .Plus a b => return (← denote_expr a) + (← denote_expr b)
  | .Minus a b => return (← denote_expr a) - (← denote_expr b)
  | .Mult a b => return (← denote_expr a) * (← denote_expr b)

def «while» (step : computation (PUnit ⊕ PUnit)) : computation PUnit :=
  .iter ⟨⟩ fun _ => step

def is_true (v : value) : Bool := v != 0

def denote_imp : stmt → computation PUnit
  | .Assign x e => do let v ← denote_expr e; CTree.trigger (E := MemE) (.wr x v)
  | .Seq a b => denote_imp a >>= fun _ => denote_imp b
  | .If i t e => do if is_true (← denote_expr i) then denote_imp t else denote_imp e
  | .While t b => «while» do
    if is_true (← denote_expr t) then
      let _ ← denote_imp b
      return .inl ⟨⟩
    else return .inr ⟨⟩
  | .Branch a b => CTree.br2 (denote_imp a) (denote_imp b)
  | .Skip => pure ⟨⟩
  | .Block => .stuck

abbrev env := List (var × value)

def lookup_default (x : var) (d : value) (s : env) : value := (s.lookup x).getD d

def alist_add (x : var) (v : value) (s : env) : env := (x, v) :: s.filter (·.1 != x)

def handle_imp : Handler MemE (StateT env (CTree.{0,0} voidE B2))
  | .rd x => fun s => pure (lookup_default x 0 s, s)
  | .wr x v => fun s => pure (⟨⟩, alist_add x v s)

def interp_imp (t : computation PUnit) : StateT env (CTree.{0,0} voidE B2) PUnit :=
  interp_state handle_imp t

scoped notation "⟦" c "⟧" => denote_imp c
scoped notation:max "ℑ " c:max => interp_imp (denote_imp c)

theorem branch_commut (a b : stmt) : ⟦.Branch a b⟧ ~ ⟦.Branch b a⟧ :=
  br2_commut _ _

theorem branch_assoc (a b c : stmt) : ⟦.Branch a (.Branch b c)⟧ ~ ⟦.Branch (.Branch a b) c⟧ :=
  sbisim_symm (br2_assoc _ _ _)

theorem branch_idem (a : stmt) : ⟦.Branch a a⟧ ~ ⟦a⟧ := br2_idem _

theorem branch_congr (a a' b b' : stmt) (ha : ⟦a⟧ ~ ⟦a'⟧) (hb : ⟦b⟧ ~ ⟦b'⟧) :
    ⟦.Branch a b⟧ ~ ⟦.Branch a' b'⟧ := by
  apply sbisim_br_id
  rintro ⟨b⟩
  cases b <;> assumption

theorem branch_block_l (a : stmt) : ⟦.Branch .Block a⟧ ~ ⟦a⟧ := br2_stuck_l _

theorem branch_block_r (a : stmt) : ⟦.Branch a .Block⟧ ~ ⟦a⟧ := br2_stuck_r _

theorem handle_imp_is_simple : ∀ e s, is_simple (handle_imp e s) := by
  intro e s
  cases e <;> exact is_simple_ret _

theorem branch_block_r_interp (a : stmt) (s : env) : ℑ (.Branch a .Block) s ~ ℑ a s :=
  interp_state_sbisim_eq (h := handle_imp) handle_imp_is_simple (branch_block_r a) s

theorem alist_add_alist_add (k : var) (v v' : value) (l : env) :
    alist_add k v (alist_add k v' l) = alist_add k v l := by
  simp [alist_add, List.filter_filter]

theorem branch_ex (s : env) :
    ℑ (.Branch (.Seq (.Assign "x" (.Lit 0)) (.Assign "x" (.Lit 1))) .Block) s ~
      ℑ (.Assign "x" (.Lit 1)) s := by
  apply sbisim_trans (branch_block_r_interp _ s)
  change CTree.guard (CTree.guard (CTree.ret (PUnit.unit, alist_add "x" 1 (alist_add "x" 0 s)))) ~
    CTree.guard (CTree.ret (PUnit.unit, alist_add "x" 1 s))
  rw [alist_add_alist_add]
  exact sb_guard _

end Examples.ImpBr
