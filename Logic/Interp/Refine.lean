/- SPDX-License-Identifier: MIT -/
module

public import Logic.Yield.Scheduler
public import Logic.CTree.Core

/-!
# Round-robin refinement of finite branches and branch freedom

`refine_rr` resolves every finite (`Bn`) branch by the alternative selected by a round-robin
cursor, and `BranchFree` characterizes trees without any branch node
(← `CTree/Interp/Refine.v`). This standalone branch refiner supports hidden-branching
counterexamples; ordinary pool scheduling uses the event-only policy interpreter instead.
-/

@[expose] public section
universe u v
namespace Tisl
open CTree CTree.FixedPoint
open Event (Effect)
open Tisl.Yield (rr_pick)

section Refine
variable {E : Effect.{u}} {A : Type (max u v)}

/-- One round-robin turn consumes an observation from the input tree. -/
def refine_rr_body : CTree.{u,v} E Bn A × Nat →
    CTree.{u,max u v + 1} E Bn ((CTree.{u,v} E Bn A × Nat) ⊕ ULift.{max u v + 1} (A × Nat))
  | (t, c) => match t.head with
    | .ret x => pure (.inr (.up (x, c)))
    | .stuck => .stuck
    | .step q => .step (pure (.inl (q, c)))
    | .guard q => pure (.inl (q, c))
    | .vis e k => .vis e fun x => pure (.inl (k x, c))
    | .br ⟨0⟩ _ => .stuck
    | .br ⟨n + 1⟩ k => pure (.inl (k ⟨rr_pick n c⟩, c + 1))

/-- Round-robin refinement: every branch node picks the alternative selected by the cursor and
advances it; a branch with no alternative is `stuck`. Guards, steps and events leave the cursor
alone. -/
def refine_rr (t : CTree.{u,v} E Bn A) (cursor : Nat) :
    CTree.{u,max u v + 1} E Bn (ULift.{max u v + 1} (A × Nat)) :=
  .iter (t, cursor) refine_rr_body

theorem head_refine_rr (t : CTree.{u,v} E Bn A) (c : Nat) :
    (refine_rr t c).head = match t.head with
      | .ret x => .ret (.up (x, c))
      | .stuck => .stuck
      | .step q => .step (.guard (refine_rr q c))
      | .guard q => .guard (refine_rr q c)
      | .vis e k => .vis e fun x => .guard (refine_rr (k x) c)
      | .br ⟨0⟩ _ => .stuck
      | .br ⟨n + 1⟩ k => .guard (refine_rr (k ⟨rr_pick n c⟩) (c + 1)) := by
  rw [refine_rr, head_iter]
  simp only [refine_rr_body]
  cases t.head with
  | br b k => rcases b with ⟨_ | n⟩ <;> rfl
  | _ => rfl

end Refine

/-! ## Branch-free trees: no `br` node anywhere (steps and `stuck` allowed) -/

section BranchFreedom
variable {E B : Effect.{u}} {A X : Type (max u v)}

/-- One layer of branch freedom over the head node of a tree. -/
inductive branchfreeF (R : CTree E B A → Prop) : CTreeF E B A (CTree E B A) → Prop
  | ret (x : A) : branchfreeF R (.ret x)
  | stuck : branchfreeF R .stuck
  | step (t : CTree E B A) : R t → branchfreeF R (.step t)
  | guard (t : CTree E B A) : R t → branchfreeF R (.guard t)
  | vis (e : E.I) (k : E.O e → CTree E B A) : (∀ x, R (k x)) → branchfreeF R (.vis e k)

theorem branchfreeF_mono {R S : CTree E B A → Prop} (h : ∀ t, R t → S t)
    {c : CTreeF E B A (CTree E B A)} : branchfreeF R c → branchfreeF S c
  | .ret x => .ret x
  | .stuck => .stuck
  | .step t ht => .step t (h t ht)
  | .guard t ht => .guard t (h t ht)
  | .vis e k hk => .vis e k fun x => h _ (hk x)

def fbranchfree : Pred (CTree E B A) →o Pred (CTree E B A) where
  toFun R t := ∀ o, Exposes t o → branchfreeF R o
  monotone' _ _ h _ H o ho := branchfreeF_mono h (H o ho)

theorem fbranchfree_iff_head (R : Pred (CTree E B A)) (t : CTree E B A) :
    fbranchfree R t ↔ branchfreeF R t.head := forall_exposes_iff

/-- `t` has no branch node. -/
def BranchFree (t : CTree E B A) : Prop := fbranchfree.gfp t

theorem branchfree_unfold (t : CTree E B A) : BranchFree t ↔ branchfreeF BranchFree t.head :=
  ⟨fun h => (fbranchfree_iff_head _ t).1 (gfp_pfp (b := fbranchfree) t h),
   fun h => b_chain (gfp_chain fbranchfree) t ((fbranchfree_iff_head _ t).2 h)⟩

/-- A one-node invariant establishes branch freedom of the whole tree; clients need only
classify their program's phases. -/
theorem branchfree_invariant (R : CTree E B A → Prop)
    (hstep : ∀ t, R t → branchfreeF R t.head) : ∀ t, R t → BranchFree t := by
  coinduction _ _ CIH
  exact fun t ht => (fbranchfree_iff_head _ t).2 (branchfreeF_mono CIH (hstep t ht))

theorem branchfree_of_head_eq {t u : CTree E B A} (h : t.head = u.head)
    (ht : BranchFree t) : BranchFree u :=
  (branchfree_unfold u).2 (h ▸ (branchfree_unfold t).1 ht)

theorem bf_ret (x : A) : BranchFree (pure x : CTree E B A) :=
  (branchfree_unfold _).2 (by simpa using .ret x)

theorem bf_stuck : BranchFree (.stuck : CTree E B A) :=
  (branchfree_unfold _).2 (by simpa using .stuck)

theorem bf_step (t : CTree E B A) (ht : BranchFree t) : BranchFree (.step t) :=
  (branchfree_unfold _).2 (by simpa using .step t ht)

theorem bf_vis (e : E.I) (k : E.O e → CTree E B A) (hk : ∀ x, BranchFree (k x)) :
    BranchFree (.vis e k) :=
  (branchfree_unfold _).2 (by simpa using .vis e k hk)

/-- Up-to-bind: binding a branch-free tree to continuations in a chain element. -/
theorem branchfree_bind_chain {R : Pred (CTree E B A)} (hR : Chain fbranchfree R) :
    ∀ (t : CTree E B X) (k : X → CTree E B A), BranchFree t → (∀ x, R (k x)) → R (t >>= k) := by
  refine tower (P := fun R : Pred (CTree E B A) => ∀ (t : CTree E B X)
    (k : X → CTree E B A), BranchFree t → (∀ x, R (k x)) → R (t >>= k)) ?_ ?_ R hR
  · intro T hT t k ht hk
    exact Pred.sInf_apply.2 fun R hRT => hT R hRT t k ht fun x => Pred.sInf_apply.1 (hk x) R hRT
  · intro R hR ih t k ht hk
    have hk' : ∀ x, R (k x) := fun x => b_chain hR (k x) (hk x)
    apply (fbranchfree_iff_head R _).2
    rw [branchfree_unfold] at ht
    rw [head_bind]
    generalize t.head = o at ht ⊢
    cases ht with
    | ret x => exact (fbranchfree_iff_head R _).1 (hk x)
    | stuck => exact .stuck
    | step q hq => exact .step _ (ih q k hq hk')
    | guard q hq => exact .guard _ (ih q k hq hk')
    | vis e g hg => exact .vis e _ fun x => ih (g x) k (hg x) hk'

theorem branchfree_bind (t : CTree E B X) (k : X → CTree E B A) (ht : BranchFree t)
    (hk : ∀ x, BranchFree (k x)) : BranchFree (t >>= k) :=
  branchfree_bind_chain (gfp_chain _) t k ht hk

theorem branchfree_iter {I : Type (max u v)} (body : I → CTree.{u,v} E B (I ⊕ A))
    (hbody : ∀ i, BranchFree (body i)) : ∀ i, BranchFree (CTree.iter i body) := by
  coinduction R hR CIH
  intro i
  apply (fbranchfree_iff_head R _).2
  rw [head_iter, ← fbranchfree_iff_head]
  refine branchfree_bind_chain (.step hR) _ _ (hbody i) fun x => ?_
  cases x with
  | inl j => exact (fbranchfree_iff_head R _).2 (.guard _ (CIH j))
  | inr r => exact (fbranchfree_iff_head R _).2 (.ret r)

end BranchFreedom
end Tisl
