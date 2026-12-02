/- SPDX-License-Identifier: MIT -/
module

public import CTree.Core.Definitions

/-!
# General recursion

`mrec ctx d` runs the body `ctx d` and answers each recursive call `vis (inl d') k` by running
`ctx d' >>= k`. Calls need not be tail calls and the bodies need not terminate
(← `Interp/Recursion.v`).

The loop state of `interp_mrec` is the residual tree itself. A `CTree.{u,0}` lives in
`Type (u+1)`, so the interpreter returns a `CTree.{u,u+1}` and lifts its result with `ULift`.
-/

@[expose] public section
universe u
namespace CTree
open Event (Effect Handler)

variable {D E B : Effect.{u}}

/-- One turn of `interp_mrec`: expose a layer of `t`. A recursive call restarts the loop on the
callee's body followed by the caller's continuation, without emitting a label. -/
def interp_mrec_match (ctx : Handler D (CTree.{u,0} (D ⊕ₑ E) B)) {T : Type u}
    (t : CTree.{u,0} (D ⊕ₑ E) B T) :
    CTree.{u,u+1} E B (CTree.{u,0} (D ⊕ₑ E) B T ⊕ ULift.{u+1} T) :=
  match t.head with
  | .ret r => .ret (.inr (.up r))
  | .stuck => .stuck
  | .step t => .step (.ret (.inl t))
  | .guard t => .ret (.inl t)
  | .vis (.inl d) k => .ret (.inl (ctx d >>= k))
  | .vis (.inr e) k => .vis e fun x => .ret (.inl (k x))
  | .br c k => .br c fun x => .ret (.inl (k x))

/-- Interpret a tree in the context of a mutually recursive definition `ctx`. -/
def interp_mrec (ctx : Handler D (CTree.{u,0} (D ⊕ₑ E) B)) {T : Type u}
    (t : CTree.{u,0} (D ⊕ₑ E) B T) : CTree.{u,u+1} E B (ULift.{u+1} T) :=
  .iter t (interp_mrec_match ctx)

/-- Unfold a mutually recursive definition into separate trees, resolving the mutual
references. -/
def mrec (ctx : Handler D (CTree.{u,0} (D ⊕ₑ E) B)) (d : D.I) :
    CTree.{u,u+1} E B (ULift.{u+1} (D.O d)) :=
  interp_mrec ctx (ctx d)

/-- Make a recursive call in the handler argument of `mrec`. -/
def trigger_inl1 (d : D.I) : CTree.{u,0} (D ⊕ₑ E) B (D.O d) :=
  CTree.trigger (E := D ⊕ₑ E) (.inl d)

/-- The interface of one recursive function from `X` to `Y`. Rocq's `Call a` is `a` itself, so
`unCall`, `calling` and `calling'` are identities and have no Lean counterpart. -/
@[implicit_reducible] def callE (X Y : Type u) : Effect.{u} := ⟨X, fun _ => Y⟩

/-- Interpret a single recursive definition. -/
def rec {X Y : Type u} (body : X → CTree.{u,0} (callE X Y ⊕ₑ E) B Y) (a : X) :
    CTree.{u,u+1} E B (ULift.{u+1} Y) :=
  mrec (D := callE X Y) body a

/-- The recursive call in the body given to `rec`. -/
def call {X Y : Type u} (x : X) : CTree.{u,0} (callE X Y ⊕ₑ E) B Y :=
  CTree.trigger (E := callE X Y ⊕ₑ E) (.inl x)

end CTree
