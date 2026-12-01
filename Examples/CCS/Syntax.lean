/- SPDX-License-Identifier: MIT -/
module

public import CTree

/-! CCS channels, actions and processes (← CCS/Syntax.v). -/

@[expose] public section
namespace Examples.CCS

abbrev chan := String

inductive action
  | Send (c : chan)
  | Rcv (c : chan)
  deriving DecidableEq

def op : action → action
  | .Send c => .Rcv c
  | .Rcv c => .Send c

def eqb_action : action → action → Bool
  | .Send c, .Send d | .Rcv c, .Rcv d => c == d
  | _, _ => false

theorem eqb_action_refl (a : action) : eqb_action a a = true := by cases a <;> simp [eqb_action]

def are_opposite (a b : action) : Bool := eqb_action a (op b)

inductive term
  | DoneT
  | TauT (P : term)
  | ActionT (a : action) (P : term)
  | ParaT (P1 P2 : term)
  | PlusT (P1 P2 : term)
  | RestrictT (c : chan) (P : term)
  | rep (P : term)

namespace CCSNotations
scoped infixr:80 " · " => term.ActionT
scoped infixl:65 " ∥ " => term.ParaT
scoped notation:80 P:81 " ∖ " c:81 => term.RestrictT c P
end CCSNotations

namespace Ex
def a := "a"
def b := "b"
def ex (P Q : term) : term :=
  .RestrictT a (.ParaT (.PlusT (.ActionT (.Send a) P) (.ActionT (.Send b) .DoneT))
    (.ActionT (.Rcv a) Q))
end Ex
end Examples.CCS
