/- SPDX-License-Identifier: MIT -/
module

public import CTree.Interp.Fold

/-! State operations for tree interpreters. `StateT` returns `(value, state)`. -/

@[expose] public section
namespace CTree
open Event (Effect Handler Subeffect)

variable {E C : Effect.{u}} {S : Type u}

section StateMonadOperations
variable {M : Type u → Type v}

instance [Functor M] [MonadIter M] : MonadIter (StateT S M) where
  iter body init s := MonadIter.iter (fun (i, s) =>
    (fun (r, s') => Sum.map (·, s') (·, s') r) <$> body i s) (init, s)

variable [Monad M]

instance [MonadBr C M] : MonadBr C (StateT S M) := ⟨fun c s => do let x ← mbr c; pure (x, s)⟩
instance [MonadTrigger E M] : MonadTrigger E (StateT S M) :=
  ⟨fun e s => do let x ← mtrigger e; pure (x, s)⟩
instance [MonadStuck M] : MonadStuck (StateT S M) := ⟨fun _ => mstuck⟩
instance [MonadStep M] : MonadStep (StateT S M) := ⟨fun s => do let _ ← mstep; pure (⟨⟩, s)⟩

end StateMonadOperations

section StateE
variable (S : Type u)

/-- Operations of the state effect (Rocq `stateE`'s constructors `Get`, `Put`). -/
inductive StateOp
  | get
  | put (s : S)

/-- The state effect: `get` answers the state, `put s` answers `⟨⟩`. -/
def stateE : Effect.{u} := ⟨StateOp S, fun | .get => S | .put _ => PUnit⟩

variable {S}

/-- Read the state. -/
def get [stateE S -< E] : CTree.{u,0} E C S := CTree.trigger' (stateE S) StateOp.get

/-- Overwrite the state. -/
def put [stateE S -< E] (s : S) : CTree.{u,0} E C PUnit := CTree.trigger' (stateE S) (StateOp.put s)

/-- The standard handler of the state effect. -/
def h_state : Handler (stateE S) (StateT S (CTree.{u,0} E C))
  | .get => fun s => pure (s, s)
  | .put s' => fun _ => pure (⟨⟩, s')

/-- Re-emit an event, leaving the state unchanged. -/
def pure_state (e : E.I) : StateT S (CTree.{u,0} E C) (E.O e) := fun s =>
  CTree.trigger e >>= fun x => pure (x, s)

end StateE
end CTree
