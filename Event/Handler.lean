/- SPDX-License-Identifier: MIT -/
module

public import Event.Effect

@[expose] public section
namespace Event

/-- A handler implements each event in `M` at its prescribed response type. -/
abbrev Handler (E : Effect.{u}) (M : Type u → Type v) := (e : E.I) → M (E.O e)

/-- Case analysis on an event sum: a handler for `E1 ⊕ₑ E2` from handlers for each side. -/
def h_sum {E1 E2 : Effect.{u}} {M : Type u → Type v} (h1 : Handler E1 M) (h2 : Handler E2 M) :
    Handler (E1 ⊕ₑ E2) M
  | .inl e => h1 e
  | .inr e => h2 e

end Event
