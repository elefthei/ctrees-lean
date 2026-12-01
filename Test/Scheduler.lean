/- SPDX-License-Identifier: MIT -/
module

import Logic
import all Init.Data.Array.Basic  -- Reduce `eraseIdx` when the fork parent returns.

namespace Test.Scheduler
open CTree CTree.CTree Tisl Tisl.Yield
open Event (Effect)

/-! Native terminal values, including returns above and below the event universe. -/

example {E B : Effect.{0}} :
    ktrans (pure Nat : CTree.{0,1} E B Type) .pure .stuck (.done (Nat : Type)) :=
  .done Nat (trans_ret Nat)

example {E B : Effect.{0}} (op : E.I) (a : E.O op) :
    ktrans (pure Nat : CTree.{0,1} E B Type) (.obs op a) .stuck (.finish op a (Nat : Type)) :=
  .finish op a Nat (trans_ret Nat)

example {E : Effect.{1}} : World.{1,0} E := .done (3 : Nat)

example {E : Effect.{1}} : TiclR.{1,0} E Nat := .ret (fun n _ => n = 3)

private def prog {B : Effect.{0}} : CTree.{0,1} (stateE Nat) B Type :=
  .iter (ULift.up.{1} false) fun j =>
    if j.down then .vis StateOp.get fun (n : Nat) => pure (.inr (if n = 7 then Bool else Nat))
    else .vis (StateOp.put (7 : Nat)) fun _ => pure (.inl (.up true))

example {F B : Effect.{0}} :
    trans (.val ((Bool, 7) : Type × Nat))
      (interp_stateL (h_state (E := F) (C := B)) (prog (B := B)) 1) .stuck :=
  trans_iff_headStep.2 (HeadStep.guard (HeadStep.guard (HeadStep.guard HeadStep.val)))

example {E B : Effect.{0}} : entails (.ret (fun (T : Type) _ => T = Nat))
    (pure Nat : CTree.{0,1} E B Type) .pure := ret_ret .pure rfl

section Raw
variable {E B : Effect.{0}} [Bn -< B]

example (v : Pool E B 2) : (schedule_rr 2 v none 0).head =
    .vis (.inr (0 : Nat)) fun _ => .guard (schedule_rr 2 v (some 0) 1) := rfl

example (v : Pool E B 0) : (schedule 0 v none).head = .ret (⟨⟩ : PUnit.{2}) := rfl

example (v : Pool E B 1) (h : v[0].head = .stuck) :
    (schedule 1 v (some 0)).head = .stuck := schedule_focused_stuck 0 v 0 h

end Raw

section Interpreted
variable {E F B : Effect.{0}} {W S : Type} [Bn -< B]

example (h : (op : E.I) → StateT S (CTree.{0,0} F B) (E.O op)) (ts : Pool E B 1) (s : S)
    (w : World.{0,1} F) (hw : NotDone w) :
    ktrans (interp_schedule_nd h 1 ts none s) w
      (guards 3 (interp_schedule_nd h 1 ts (some 0) s)) w := by
  apply Ktrans.tau hw
  apply trans_iff_headStep.2
  rw [interp_schedule_nd_select_zero_head]
  exact HeadStep.step

example (h : (op : E.I) → StateT S (ctreeW.{0,0} W Bn) (E.O op)) (ts : Pool E Bn 1) (s : S)
    (w : World.{0,1} (writerE (W ⊕ Nat))) (hw : NotDone w) :
    ktrans (interp_schedule_rr h 1 ts none 0 s) w
      (guards 2 (interp_schedule_rr h 1 ts (some 0) 1 s)) (.obs (.inr (0 : Nat)) ⟨⟩) := by
  apply Ktrans.obs _ _ hw
  apply trans_iff_headStep.2
  rw [interp_schedule_rr_select_head h 0 ts 0 s]
  exact HeadStep.obs (E := writerE (W ⊕ Nat)) (e := .inr 0)
    (k := fun _ => guards 2 (interp_schedule_rr h 1 ts (some 0) 1 s)) ⟨⟩

end Interpreted

/-! The bounded reader is test-only. It follows hidden choices without counting them as events. -/

private inductive PulseEvent where
  | point (size : Nat)
  | offered (size slot : Nat)
  | pick (slot : Nat)
  | user (id : Nat)
  deriving DecidableEq

private def worker (id : Nat) : Thread (writerE Nat) Bn :=
  .vis (.inr (.inr id)) fun _ => pure ⟨⟩

private def pulsePrefix {E : Effect.{0}} {X : Type v}
    (decode : (e : E.I) → E.O e × PulseEvent) :
    Nat → Nat → List Nat → CTree.{0,v} E Bn X → Option (List PulseEvent)
  | _, 0, _, _ => some []
  | 0, _ + 1, _, _ => none
  | fuel + 1, n + 1, script, t => match t.head with
    | .ret _ | .stuck | .br ⟨0⟩ _ => none
    | .guard u | .step u => pulsePrefix decode fuel (n + 1) script u
    | .vis e k =>
      let (a, event) := decode e
      (event :: ·) <$> pulsePrefix decode fuel n script (k a)
    | .br ⟨1⟩ k => pulsePrefix decode fuel (n + 1) script (k ⟨0⟩)
    | .br ⟨m + 2⟩ k => match script with
      | [] => none
      | i :: rest =>
        if hi : i < m + 2 then pulsePrefix decode fuel (n + 1) rest (k ⟨⟨i, hi⟩⟩) else none

private def decodePick : (e : (writerE Nat ⊕ₑ schedE).I) → (writerE Nat ⊕ₑ schedE).O e × PulseEvent
  | .inl id => (⟨⟩, .user id)
  | .inr i => (⟨⟩, .pick i)

private def parentFork : Thread (writerE Nat) Bn :=
  .vis (.inr (.inl ⟨⟩)) fun b => worker (if b then 1 else 0)

example : pulsePrefix decodePick 80 3 [] (schedule_rr 1 #v[parentFork] (some 0) 0) =
    some [.user 0, .pick 0, .user 1] := by decide +kernel

private def decodeOffers : (e : (scheduler_observedE (writerE Nat)).I) →
    (scheduler_observedE (writerE Nat)).O e × PulseEvent
  | .inl (.point n) => (⟨⟩, .point n)
  | .inl (.offered r) => (⟨⟩, .offered r.slot_pool_size r.slot_live_slot.val)
  | .inr (.inl id) => (⟨⟩, .user id)
  | .inr (.inr i) => (⟨⟩, .pick i)

private def twoPulses := schedule_with_offers 2 #v[worker 0, worker 1] none

example : pulsePrefix decodeOffers 80 5 [1] twoPulses =
    some [.point 2, .offered 2 0, .offered 2 1, .pick 1, .user 1] := by decide +kernel

example : pulsePrefix decodeOffers 80 5 [0] twoPulses =
    some [.point 2, .offered 2 0, .offered 2 1, .pick 0, .user 0] := by decide +kernel

example : pulsePrefix decodeOffers 80 5 [2] twoPulses = none := by decide +kernel

example : pulsePrefix decodeOffers 80 5 [] twoPulses = none := by decide +kernel

example : pulsePrefix decodeOffers 0 0 [] twoPulses = some [] := rfl

example {E B : Effect.{0}} [Bn -< B] (v : Pool E B 2) :
    (schedule_with_offers 2 v none).head = .vis (.inl (.point 2)) fun _ =>
      .vis (.inl (.offered (live_slot_ref (0 : Fin 2)))) fun _ =>
      .vis (.inl (.offered (live_slot_ref (1 : Fin 2)))) fun _ =>
      CTree.brn 2 fun i => .vis (.inr (.inr (slot_index i))) fun _ =>
        .guard (schedule_with_offers 2 v (some i)) := rfl

example {E B : Effect.{0}} [Bn -< B] (v : Pool E B 2) :
    (schedule_with_offers_offer_prefix 2 1 (fun _ => 1) v).head =
      .vis (.inl (.offered (live_slot_ref (1 : Fin 2)))) fun _ =>
        schedule_with_offers_offer_prefix 2 0 (fun _ => 1) v := rfl

example : pulsePrefix decodeOffers 81 5 [1] (CTree.brn 1 fun _ => twoPulses) =
    pulsePrefix decodeOffers 80 5 [1] twoPulses := by decide +kernel

example : pulsePrefix decodeOffers 1 5 [1] twoPulses = none ∧
    pulsePrefix decodeOffers 1 1 [] (pure (⟨⟩ : PUnit.{2})) = none ∧
    pulsePrefix (X := PUnit.{2}) decodeOffers 1 1 [] .stuck = none ∧
    pulsePrefix (X := PUnit.{2}) decodeOffers 1 1 [] (CTree.brn 0 Fin.elim0) = none := by
  decide +kernel

/-! A loop-root yield has the same segment and owned action as its observed head. -/

private def yielding {E B : Effect.{0}} : Thread E B :=
  .iter (⟨⟩ : PUnit.{1}) (fun _ => .vis (.inl ⟨⟩) fun _ => pure (.inr (⟨⟩ : PUnit.{1})))

example {E B : Effect.{0}} {W S : Type}
    (h : (e : E.I) → StateT S (ctreeW.{0,0} W B) (E.O e)) (s : S) :
    ThreadSegment h (fun _ t u => t = u) yielding s [] (pure ⟨⟩) s :=
  .of_head_eq (u := .vis (.inl ⟨⟩) (fun _ => pure ⟨⟩)) rfl (.yield (fun _ => pure ⟨⟩) s)

open Tisl.CSL

example (c d : OwnedCfg) (a : OwnedAction) :
    focus_step c 0 #v[yielding] #v[.child] 0 a d ↔
      a = act .child .yield ∧ d = set_pool c (mk_pool 1 #v[pure ⟨⟩] #v[.child] none) := by
  rw [focus_step_head_yield c 0 #v[yielding] #v[.child] 0 (fun _ => pure ⟨⟩) 0 a d
    (HeadAfter.iff_head.2 ⟨_, .nil _, rfl⟩)]
  constructor
  · rintro ⟨k, hk, rfl, rfl⟩
    rw [show k = _ from funext hk]
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨_, fun _ => rfl, rfl, rfl⟩

example (t : Thread sE Bn) (ht : unguarded t) : ¬ headed spin t := by
  intro h
  obtain ⟨q, hq⟩ := self_guard_headed_guard _ t rfl h
  exact (unguarded_iff_head.mp ht) q hq

example {E B : Effect.{0}} : galigned (spin : Thread E B) spin := galigned_refl _

example : FairScheduler rr_scheduler := rr_fair

example : ¬ FairScheduler nd_scheduler := nd_not_fair

end Test.Scheduler
