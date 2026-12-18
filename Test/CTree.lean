/- SPDX-License-Identifier: MIT -/
module

import CTree

namespace Test
open CTree CTree.CTree
open Event (Effect Handler)

variable {E B : Effect.{0}} {R : Type}

/-! Structural computation and guarded loop turns. -/

example (k : Nat → CTree E B Nat) : ((.stuck : CTree E B Nat) >>= k) = .stuck := by simp

example : (CTree.step (pure 1) >>= fun x => pure (x + 1) : CTree E B Nat) = .step (pure 2) := by
  simp

private def d {I A : Type} (j : I) (e : E.I) (_ : I) : CTree E B (I ⊕ A) :=
  .vis e fun _ => .guard (.ret (.inl j))

example {I A : Type} (j : I) (e : E.I) :
    head (.iter j (d (A := A) (B := B) j e)) =
      .vis e fun _ => .guard (.guard (.iter j (d j e))) := rfl

example {I S : Type} (i : I) (s : I → CTree E B (I ⊕ R)) (k : R → CTree E B S) :
    (iter i s >>= k) = .iter i fun j => s j >>= bindK k := rfl

private def countedTurn (again : Bool) : StateT Nat (CTree.{0,0} E B) (Bool ⊕ Nat) :=
  fun s => if again then pure (.inr s, s + 1) else pure (.inl true, s + 2)

-- The second turn reads the first turn's state and returns its own final state.
example : trans (.val ((5, 6) : Nat × Nat))
    ((MonadIter.iter (countedTurn (E := E) (B := B)) false).run 3) .stuck :=
  .iter (.guard (.iter .val))

example {S T : Type} (t : CTree E B R) (k : R → CTree E B S) (h : S → CTree E B T) :
    (t >>= k) >>= h = t >>= fun x => k x >>= h := CTree.bind_assoc _ _ _

/-! The tactics of `Coinduction.Tactics`. -/

section Tower
open Coinduction

def constB (p : Prop) : Rel Nat Nat →o Rel Nat Nat := OrderHom.const _ fun _ _ => p

example (x y : Nat) : gfp (constB True) x y := by
  coinduction R _
  trivial

example (x y : Nat) : ¬ gfp (constB False) x y := by
  intro h
  step at h
  exact h

example (b : Rel Nat Nat →o Rel Nat Nat) (R : Chain b) (x y : Nat) (h : b R x y) : R x y := by
  step
  exact h

example (t u : CTree E B Nat) (h : t ~ u) : u ~ t := by
  revert t u
  coinduction R H
  intro t u h
  step at h
  exact ⟨fun l u' hu => let ⟨l', t', ht, h', hl⟩ := h.2 l u' hu; ⟨l', t', ht, H _ _ h', hl.symm⟩,
    fun l t' ht => let ⟨l', u', hu, h', hl⟩ := h.1 l t' ht; ⟨l', u', hu, H _ _ h', hl.symm⟩⟩

end Tower

/-! Loop presentations, behavioural equality and strong transitions. -/

example : (spin : CTree E B Nat) ≠ .guard spin := nofun
example : (spin : CTree E B Nat).head = (guard spin).head := rfl
example : (spin : CTree E B Nat) ~ (.guard spin : CTree E B Nat) := sbisim_spin_unfold
example : ¬ (spin : CTree E B Nat) ~ (spinS : CTree E B Nat) :=
  fun h => spinS_not_isStuck (isStuck_sbisim (sbisim_symm h) spin_isStuck)
example {I : Type} (i : I) (s : I → CTree E B (I ⊕ Nat)) :
    (iter i s).head = (s i >>= iterK s).head := head_iter i s

example (p : CTree E B Nat)
    (step : CTree E B Nat → CTree.{0,1} E B (CTree E B Nat ⊕ PUnit.{2})) :
    (CTree.iter p step : CTree.{0,1} E B PUnit.{2}).head = (step p >>= iterK step).head :=
  head_iter p step

example (t : CTree E B Nat) :
    (CTree.lift t : CTree.{0,1} E B (ULift Nat)).head = CTreeF.map ULift.up CTree.lift t.head :=
  head_lift t

example (e : E.I) (k : E.O e → CTree E B Nat) (x : E.O e) [DecidableEq E.I] [DecidableEq B.I] :
    (CTree.vis e k).after [.obs e x] = k x := by simp [CTree.after, CTree.head, CTreeF.child]

example (t u : CTree E B02 Nat) : trans .tau (CTree.brS2 t u) u := trans_brS2_r

example : trans (.val 2) ((pure 1 : CTree E B Nat) >>= fun x => pure (x + 1)) .stuck :=
  trans_bind_r (trans_ret 1) (trans_ret 2)

example (x : Nat) :
    trans (.val x) (.iter () (fun _ => .ret (.inr x)) : CTree E B Nat) .stuck :=
  .iter .val

-- A restart preserves the next label and the exact residual, without inserting a tau.
example {I : Type} (body : I → CTree E B (I ⊕ Nat)) (i j : I)
    (restart : body i = .ret (.inl j)) (l : Label E) (u : CTree E B Nat) :
    trans l (.iter i body) u ↔ trans l (.iter j body) u := by
  calc
    trans l (.iter i body) u ↔ trans l (body i >>= iterK body) u := trans_iter
    _ ↔ trans l (.iter j body) u := by rw [restart]; exact ⟨trans_guard_inv, trans_guard⟩

example : isStuck (CTree.spin : CTree E B Nat) := spin_isStuck

example (l : Label E) (u : CTree E B Nat) (h : trans l (pure 3) u) : l = .val 3 :=
  (trans_ret_inv h).2

/-! Strong bisimulation. -/

example (t : CTree E B Nat) : t ≲ t := ssim_refl t

example : (CTree.guard (pure 1) : CTree E B Nat) ~ (pure 1 : CTree E B Nat) := sb_guard _

/-! `gcongr`, `grw` and `calc` use the registered congruences of `~` and `sbisim' Eq`. -/

example (t u : CTree E B R) (k : R → CTree E B Nat) (h : t ~ u) : (t >>= k) ~ (u >>= k) := by
  gcongr

example (t u : CTree E B R) (k k' : R → CTree E B Nat) (h : t ~ u) (hk : ∀ x, k x ~ k' x) :
    (t >>= k) ~ (u >>= k') := by
  gcongr with x
  exact hk x

-- `grw` rewrites below `vis`, `step` and `>>=`, with a hypothesis and with a law.
example (e : E.I) (t u : CTree E B R) (k : R → CTree E B Nat) (h : t ~ u) :
    CTree.vis e (fun _ => .step (.guard (t >>= k))) ~ .vis e fun _ => .step (u >>= k) := by
  grw [h, sb_guard]

-- The right-hand side is rewritten by symmetry.
example (t u : CTree E B2 R) (v : CTree E B2 R) (h : t ~ u) : CTree.br2 v u ~ .br2 v t := by
  grw [h]

example {I : Type} (i : I) (s : I → CTree E B (I ⊕ Nat)) :
    CTree.iter i (fun j => .guard (s j)) ~ .iter i s := by
  grw [sb_guard]

example (t u v : CTree E B R) (h₁ : t ~ u) (h₂ : u ~ v) : CTree.step t ~ .step v :=
  calc CTree.step t ~ .step u := by gcongr
    _ ~ .step v := by gcongr

example (t u : CTree E B R) (k : R → CTree E B Nat) (h : sbisim' Eq t u) :
    sbisim' Eq (CTree.guard (u >>= k)) (.guard (t >>= k)) := by
  grw [h]

example {I : Type} (i : I) (s : I → CTree E B (I ⊕ Nat)) :
    iter i s ~ s i >>= iterK s := sbisim_iter_unfold

-- A body that always restarts the outer loop distinguishes flattening from dropping that loop.
example :
    let k : PUnit → CTree E B (PUnit ⊕ (PUnit ⊕ Nat)) := fun _ => .ret (.inr (.inl ⟨⟩))
    ¬ (iter ⟨⟩ fun j => iter j k) ~ iter ⟨⟩ k := by
  intro k h
  have loops : (iter ⟨⟩ fun j => iter j k) ~ (spin : CTree E B Nat) :=
    sbisim_iter_codiagonal k ⟨⟩
  have silent := isStuck_sbisim loops spin_isStuck
  have returns : trans (.val (Sum.inl PUnit.unit : PUnit ⊕ Nat)) (iter ⟨⟩ k) .stuck := .iter .val
  obtain ⟨l, u, hu, _, _⟩ := (sbisim_unfold.1 h).2 _ _ returns
  exact silent l u hu

example (c : B.I) : (spin : CTree E B Nat) ~ (spin_gen c : CTree E B Nat) :=
  sbisim_unfold.2 (isStuck_sb spin_isStuck (spin_gen_isStuck _))

example (t u : CTree E B2 R) : CTree.br2 t u ~ .br2 u t := br2_commut t u

/-! General recursion: `mrec` and `rec` tie the knot of bodies that call themselves. -/

/-- Rocq's even/odd example: `(true, n)` asks whether `n` is even, `(false, n)` whether odd. -/
private def parity :
    Handler (callE (Bool × Nat) Bool) (CTree.{0,0} (callE (Bool × Nat) Bool ⊕ₑ E) B)
  | (b, 0) => pure b
  | (b, n + 1) => trigger_inl1 (!b, n)

-- Three mutual calls, each a silent restart, then the answer: 3 is not even.
example : trans (.val (ULift.up false)) (mrec (parity (E := E) (B := B)) (true, 3)) .stuck :=
  .iter (.guard (.iter (.guard (.iter (.guard (.iter .val))))))

private def sumTo : Nat → CTree.{0,0} (callE Nat Nat ⊕ₑ E) B Nat
  | 0 => pure 0
  | n + 1 => call n >>= fun r => pure (r + n + 1)

-- The calls are not tail calls: each caller's continuation runs after its callee returns.
example : trans (.val (ULift.up 3)) (rec (sumTo (E := E) (B := B)) 2) .stuck :=
  .iter (.guard (.iter (.guard (.iter .val))))

-- An external event passes through; the residual interpreter sits behind the loop's guard.
example {D : Effect.{0}} (ctx : Handler D (CTree.{0,0} (D ⊕ₑ E) B)) (e : E.I)
    (k : E.O e → CTree.{0,0} (D ⊕ₑ E) B Nat) :
    (interp_mrec ctx (.vis (.inr e) k)).head = .vis e fun x => .guard (interp_mrec ctx (k x)) :=
  rfl

/-! Facts about general recursion: `rec` answers the calls of its body, and `interp_mrec`
preserves `~` only when those calls are simple. -/

-- The recursive equation of `sumTo`: the bind law exposes its call, which `rec sumTo n` answers.
example (n : Nat) : rec (sumTo (E := E) (B := B)) (n + 1) ~
    rec (sumTo (E := E) (B := B)) n >>= fun r => pure (ULift.up (r.down + n + 1)) := by
  change interp_mrec sumTo (call n >>= fun r => pure (r + n + 1)) ~ _
  grw [interp_mrec_bind, call, interp_mrec_trigger]
  gcongr with r
  · rfl
  · exact sbisim_of_head (head_interp_mrec _ _)

-- `grw` rewrites under `interp_mrec` when every call is simple.
example {D : Effect.{0}} (ctx : Handler D (CTree.{0,0} (D ⊕ₑ E) B))
    (hh : ∀ d, is_simple (mrec ctx d)) (t u : CTree.{0,0} (D ⊕ₑ E) B R) (h : t ~ u) :
    interp_mrec ctx t ~ interp_mrec ctx u := by
  grw [h]
  exact hh

-- Without that hypothesis the congruence fails: a call with no answers is stuck, yet its body
-- steps.
example :
    let D : Effect.{0} := ⟨PUnit, fun _ => PEmpty⟩
    let ctx : Handler D (CTree.{0,0} (D ⊕ₑ E) B) := fun _ => .step .stuck
    let t : CTree.{0,0} (D ⊕ₑ E) B R := .vis (.inl ⟨⟩) nofun
    let u : CTree.{0,0} (D ⊕ₑ E) B R := .stuck
    t ~ u ∧ ¬ interp_mrec ctx t ~ interp_mrec ctx u := by
  intro D ctx t u
  refine ⟨sbisim_unfold.2 (isStuck_sb (fun _ _ h => ?_) stuck_isStuck), fun h => ?_⟩
  · obtain ⟨x, -⟩ := trans_vis_inv h
    exact nomatch x
  · exact isStuck_sbisim h (fun _ _ h => by cases trans_iff_headStep.1 h) .tau _
      (.iter (.guard (.iter .step)))

end Test
