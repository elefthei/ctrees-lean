/- SPDX-License-Identifier: MIT -/
module

public import CTree.Eq.SBisim

/-! # Strong bisimulation of iterations (← `Eq/IterFacts.v`) -/

@[expose] public section
universe u v

namespace CTree
open Event (Effect)
open CTree.FixedPoint

variable {E C : Effect.{u}} {I X : Type (max u v)} {s s' : I → CTree.{u,v} E C (I ⊕ X)}

/-- Match a transition through the finite sequence of silent loop turns that precedes it. -/
private theorem iter_match {R : Rel (CTree E C X) (CTree E C X)} (h : ∀ i, s i ~ s' i)
    (done : R .stuck .stuck) (next : ∀ a b, a ~ b → R (a >>= CTree.iterK s) (b >>= CTree.iterK s'))
    {i : I} {l : Label.{u,v} E} {v} (ht : trans l (.iter i s) v) :
    ∃ w, trans l (.iter i s') w ∧ R v w := by
  let Sim (a b : CTree E C (I ⊕ X)) :=
    ∀ l t, HeadStep l a.head t → ∃ w, trans l b w ∧ t ~ w
  have body (j : I) : Sim (s j) (s' j) := by
    intro l t ht
    obtain ⟨_, w, hw, htw, rfl⟩ := (sbisim_unfold.1 (h j)).1 _ _ ht.toTrans
    exact ⟨w, hw, htw⟩
  have go {l o v} (d : HeadStep l o v) : ∀ a b, (a >>= CTree.iterK s).head = o → Sim a b →
      ∃ w, trans l (b >>= CTree.iterK s') w ∧ R v w := by
    induction d using HeadStep.induct with
    | br x _ ih =>
      intro a b ho hab
      rcases head_bind_br_inv ho with ⟨z, _, hz⟩ | ⟨k, hk, he⟩
      · cases z <;> cases hz
      · exact ih (k x) b (by rw [he x]) fun l t ht ↦ hab l t (by rw [hk]; exact .br x ht)
    | guard _ ih =>
      intro a b ho hab
      rcases head_bind_guard_inv ho with ⟨j | r, hj, he⟩ | ⟨t, ht, rfl⟩
      · cases he
        obtain ⟨w, hw, hr⟩ := ih (s j) (s' j) (head_iter j s).symm (body j)
        obtain ⟨b', hb, _⟩ := hab _ _ (by rw [hj]; exact .val)
        cases trans_val_inv hb
        exact ⟨w, trans_bind_r hb (.guard (.iter hw)), hr⟩
      · cases he
      · exact ih t b rfl fun l u hu ↦ hab l u (by rw [ht]; exact .guard hu)
    | step =>
      intro a b ho hab
      rcases head_bind_step_inv ho with ⟨z, _, hz⟩ | ⟨t, ht, rfl⟩
      · cases z <;> cases hz
      · obtain ⟨w, hw, hr⟩ := hab _ _ (by rw [ht]; exact .step)
        exact ⟨_, trans_bind_l isVal_tau hw, next _ _ hr⟩
    | obs x =>
      intro a b ho hab
      rcases head_bind_vis_inv ho with ⟨z, _, hz⟩ | ⟨k, hk, he⟩
      · cases z <;> cases hz
      · obtain ⟨w, hw, hr⟩ := hab _ _ (by rw [hk]; exact .obs x)
        rw [he x]
        exact ⟨_, trans_bind_l isVal_obs hw, next _ _ hr⟩
    | val =>
      intro a b ho hab
      obtain ⟨j | r, hj, he⟩ := head_bind_ret_inv ho
      · cases he
      · cases he
        obtain ⟨b', hb, _⟩ := hab _ _ (by rw [hj]; exact .val)
        cases trans_val_inv hb
        exact ⟨_, trans_bind_r hb .val, done⟩
  obtain ⟨w, hw, hr⟩ := go (trans_iff_headStep.1 (trans_iter.1 ht)) _ _ rfl (body i)
  exact ⟨w, .iter hw, hr⟩

/-- Replacing each loop body by a strongly bisimilar tree preserves the iteration. -/
@[gcongr]
theorem sbisim_eq_iter (h : ∀ i, s i ~ s' i) (i : I) : CTree.iter i s ~ CTree.iter i s' := by
  revert i
  coinduction R hR ih
  intro i
  have reflR := sb_chain_refl (fun _ ↦ rfl) hR
  have next (a b : CTree E C (I ⊕ X)) (hab : a ~ b) :
      R (a >>= CTree.iterK s) (b >>= CTree.iterK s') := by
    apply sb_chain_bind_eq hR hab
    intro z
    cases z with
    | inl j => exact sbisim_clos_sb hR _ _ _ _ (sb_guard _) (ih j) (sbisim_symm (sb_guard _))
    | inr r => exact reflR _
  constructor
  · intro l v hv
    obtain ⟨w, hw, hr⟩ := iter_match h (reflR _) next hv
    exact ⟨l, w, hw, hr, rfl⟩
  · intro l w hw
    obtain ⟨v, hv, hr⟩ := iter_match (R := flip R) (fun j ↦ sbisim_symm (h j)) (reflR _)
      (fun a b hab ↦ next b a (sbisim_symm hab)) hw
    exact ⟨l, v, hv, hr, rfl⟩

end CTree
