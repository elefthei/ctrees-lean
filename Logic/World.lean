/- SPDX-License-Identifier: MIT -/
module

public import Event.Effect

/-!
# Kripke worlds

The worlds of the TICL Kripke models: no observation yet (`pure`), a visible event with its answer
(`obs`), and the two terminal worlds reached by returning a value (`done`, `finish`)
(← `Logic/World.v`).
-/

@[expose] public section
universe u r

namespace Tisl
open Event (Effect)

variable {E : Effect.{u}}

/-- Kripke worlds over the event signature `E`. -/
inductive World (E : Effect.{u}) : Type (max u (r + 1))
  | pure
  | obs (e : E.I) (v : E.O e)
  | done {X : Type r} (x : X)
  | finish {X : Type r} (e : E.I) (v : E.O e) (x : X)

/-- Worlds that carry an observation. -/
inductive NotPure : World.{u,r} E → Prop
  | obs (e : E.I) (v : E.O e) : NotPure (.obs e v)
  | finish {X : Type r} (e : E.I) (v : E.O e) (x : X) : NotPure (.finish e v x)

/-- Worlds without an observation. -/
inductive IsPure : World.{u,r} E → Prop
  | pure : IsPure .pure
  | done {X : Type r} (x : X) : IsPure (.done x)

/-- Observation worlds whose event and answer satisfy `R`. -/
inductive VisWith (R : (e : E.I) → E.O e → Prop) : World.{u,r} E → Prop
  | obs (e : E.I) (v : E.O e) : R e v → VisWith R (.obs e v)

/-- Terminal worlds whose value and predecessor world satisfy `R`. -/
inductive DoneWith {X : Type r} (R : X → World.{u,r} E → Prop) : World.{u,r} E → Prop
  | done (x : X) : R x .pure → DoneWith R (.done x)
  | finish (e : E.I) (v : E.O e) (x : X) : R x (.obs e v) → DoneWith R (.finish e v x)

/-- Terminal postconditions are covariant without changing their predecessor world. -/
theorem done_with_mono {X : Type r} {P Q : X → World.{u,r} E → Prop} (hPQ : ∀ x w, P x w → Q x w)
    {wd : World.{u,r} E} (h : DoneWith P wd) : DoneWith Q wd := by
  cases h <;> constructor <;> apply hPQ <;> assumption

/-- Terminal worlds returning exactly `x`. -/
def done_eq {X : Type r} (x : X) : World.{u,r} E → Prop := DoneWith fun x' (_ : World.{u,r} E) => x = x'

/-- `DoneOf x w wd`: returning `x` from world `w` reaches the terminal world `wd`. -/
inductive DoneOf {X : Type r} (x : X) : World.{u,r} E → World.{u,r} E → Prop
  | pure : DoneOf x .pure (.done x)
  | obs (e : E.I) (v : E.O e) : DoneOf x (.obs e v) (.finish e v x)

theorem done_of_eq {X : Type r} (x : X) (w wd : World.{u,r} E) :
    DoneOf x w wd ↔ DoneWith (fun x' w' => x = x' ∧ w = w') wd := by
  constructor
  · rintro (_ | _) <;> constructor <;> exact ⟨rfl, rfl⟩
  · rintro (_ | _) <;> rename_i h <;> obtain ⟨rfl, rfl⟩ := h <;> constructor

/-- Non-terminal worlds. -/
inductive NotDone : World.{u,r} E → Prop
  | pure : NotDone .pure
  | obs (e : E.I) (v : E.O e) : NotDone (.obs e v)

/-- Terminal worlds returning a value of type `X`. -/
inductive IsDone (X : Type r) : World.{u,r} E → Prop
  | done (x : X) : IsDone X (.done x)
  | finish (e : E.I) (v : E.O e) (x : X) : IsDone X (.finish e v x)

@[simp] theorem notDone_pure : NotDone (.pure : World.{u,r} E) := .pure
@[simp] theorem notDone_obs (e : E.I) (v : E.O e) : NotDone.{u,r} (.obs e v) := .obs e v
@[simp] theorem not_notDone_done {X : Type r} (x : X) : ¬ NotDone (.done x : World.{u,r} E) := nofun
@[simp] theorem not_notDone_finish {X : Type r} (e : E.I) (v : E.O e) (x : X) :
    ¬ NotDone (.finish e v x) := nofun
@[simp] theorem isPure_pure : IsPure (.pure : World.{u,r} E) := .pure
@[simp] theorem isPure_done {X : Type r} (x : X) : IsPure (.done x : World.{u,r} E) := .done x
@[simp] theorem not_isPure_obs (e : E.I) (v : E.O e) : ¬ IsPure.{u,r} (.obs e v) := nofun
@[simp] theorem not_isPure_finish {X : Type r} (e : E.I) (v : E.O e) (x : X) :
    ¬ IsPure (.finish e v x) := nofun
@[simp] theorem notPure_obs (e : E.I) (v : E.O e) : NotPure.{u,r} (.obs e v) := .obs e v
@[simp] theorem notPure_finish {X : Type r} (e : E.I) (v : E.O e) (x : X) :
    NotPure (.finish e v x) := .finish e v x
@[simp] theorem not_notPure_pure : ¬ NotPure (.pure : World.{u,r} E) := nofun
@[simp] theorem not_notPure_done {X : Type r} (x : X) : ¬ NotPure (.done x : World.{u,r} E) := nofun
@[simp] theorem visWith_obs {R : (e : E.I) → E.O e → Prop} {e : E.I} {v : E.O e} :
    VisWith.{u,r} R (.obs e v) ↔ R e v := ⟨fun | .obs _ _ h => h, .obs e v⟩
@[simp] theorem not_visWith_pure {R : (e : E.I) → E.O e → Prop} : ¬ VisWith R (.pure : World.{u,r} E) :=
  nofun
@[simp] theorem not_visWith_done {R : (e : E.I) → E.O e → Prop} {X : Type r} (x : X) :
    ¬ VisWith R (.done x : World.{u,r} E) := nofun
@[simp] theorem not_visWith_finish {R : (e : E.I) → E.O e → Prop} {X : Type r} (e : E.I)
    (v : E.O e) (x : X) : ¬ VisWith R (.finish e v x) := nofun

theorem not_done_dec (w : World.{u,r} E) : NotDone w ∨ ∃ X, IsDone X w := by
  cases w with
  | pure => exact .inl .pure
  | obs e v => exact .inl (.obs e v)
  | done x => exact .inr ⟨_, .done x⟩
  | finish e v x => exact .inr ⟨_, .finish e v x⟩

theorem not_pure_dec (w : World.{u,r} E) : NotPure w ∨ IsPure w := by
  cases w with
  | pure => exact .inr .pure
  | obs e v => exact .inl (.obs e v)
  | done x => exact .inr (.done x)
  | finish e v x => exact .inl (.finish e v x)

instance : DecidablePred (NotDone.{u,r} (E := E))
  | .pure => isTrue .pure
  | .obs e v => isTrue (.obs e v)
  | .done _ => isFalse nofun
  | .finish .. => isFalse nofun

instance : DecidablePred (NotPure.{u,r} (E := E))
  | .pure => isFalse nofun
  | .obs e v => isTrue (.obs e v)
  | .done _ => isFalse nofun
  | .finish e v x => isTrue (.finish e v x)

end Tisl
