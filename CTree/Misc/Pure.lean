/- SPDX-License-Identifier: MIT -/
module

public import CTree.Eq.Trans

/-! Simple handlers and deterministic silent returns (← Misc/Pure.v, Eq/Epsilon.v). -/

@[expose] public section
universe u v w
namespace CTree
open Event (Effect Subeffect)
variable {E B : Effect.{u}} {X : Type (max u v)}

inductive epsilon_det_ret : CTree.{u,v} E B X → X → Prop
  | ret {t r} : Exposes t (.ret r) → epsilon_det_ret t r
  | guard {t t' r} : Exposes t (.guard t') → epsilon_det_ret t' r → epsilon_det_ret t r

def is_simple (t : CTree.{u,v} E B X) : Prop :=
  (∀ l t', trans l t t' → IsVal l) ∨ (∀ l t', trans l t t' → ∃ r, epsilon_det_ret t' r)

theorem is_simple_ret (r : X) : is_simple (pure r : CTree.{u,v} E B X) := by
  left; intro l _ ht
  obtain ⟨rfl, rfl⟩ := trans_ret_inv ht
  exact .val r

theorem is_simple_trigger (e : E.I) : is_simple (CTree.trigger (B := B) e) := by
  right; intro l _ ht
  obtain ⟨x, rfl, rfl⟩ := trans_vis_inv ht
  exact ⟨x, .ret (.node (.ret x))⟩

theorem is_simple_trigger' (E₁ : Effect.{u}) [E₁ -< E] (e : E₁.I) :
    is_simple (CTree.trigger' (E := E) (B := B) E₁ e) := by
  right; intro l _ ht
  obtain ⟨x, rfl, rfl⟩ := trans_vis_inv ht
  exact ⟨_, .ret (.node (.ret _))⟩

private theorem epsilon_det_ret.lift {t : CTree.{u,v} E B X} {r : X} (h : epsilon_det_ret t r) :
    epsilon_det_ret (CTree.lift.{u,v,w} t) (ULift.up r) := by
  induction h with
  | ret ht => exact .ret (exposes_iff_head.2 (by rw [head_lift, ht.head_eq]; rfl))
  | guard ht _ ih => exact .guard (exposes_iff_head.2 (by rw [head_lift, ht.head_eq]; rfl)) ih

theorem is_simple_lift {t : CTree.{u,v} E B X} (h : is_simple t) :
    is_simple (CTree.lift.{u,v,w} t) := by
  rcases h with hv | hr
  · left; intro _ _ ht
    obtain ⟨l, a, rfl, _, ha⟩ := trans_lift.1 ht
    cases hv l a ha
    exact .val _
  · right; intro _ _ ht
    obtain ⟨l, a, rfl, rfl, ha⟩ := trans_lift.1 ht
    obtain ⟨r, h⟩ := hr l a ha
    exact ⟨_, h.lift⟩

section Bounded
variable {Y : Type (max u v)}

/-- A transition with fuel for silent prefixes. Each branch or guard consumes one unit. -/
inductive HeadStep.Within : Nat → Label.{u,v} E → CTreeF E B X (CTree E B X) → CTree E B X → Prop
  | br {c : B.I} (x : B.O c) {k : B.O c → CTree E B X} {n l r} :
      Within n l (k x).head r → Within (n+1) l (.br c k) r
  | guard {a : CTree E B X} {n l r} : Within n l a.head r → Within (n+1) l (.guard a) r
  | step {n a} : Within (n+1) .tau (.step a) a
  | obs {n} {e : E.I} {k : E.O e → CTree E B X} (x : E.O e) :
      Within (n+1) (.obs e x) (.vis e k) (k x)
  | val {n x} : Within (n+1) (.val x) (.ret x) .stuck

abbrev transWithin (n : Nat) (l : Label.{u,v} E) (t r : CTree E B X) :=
  HeadStep.Within n l t.head r

theorem trans_iff_exists_within {l : Label.{u,v} E} {t r : CTree E B X} :
    trans l t r ↔ ∃ n, transWithin n l t r := by
  rw [trans_iff_headStep]
  unfold transWithin
  generalize t.head = o
  constructor
  · intro h
    change ∃ n, HeadStep.Within n _ _ _
    induction h using HeadStep.induct with
    | br x _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .br x h⟩
    | guard _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .guard h⟩
    | step => exact ⟨1, .step⟩
    | obs x => exact ⟨1, .obs x⟩
    | val => exact ⟨1, .val⟩
  · rintro ⟨n, h⟩
    induction h with
    | br x _ ih => exact .br x ih
    | guard _ ih => exact .guard ih
    | step => exact .step
    | obs x => exact .obs x
    | val => exact .val

/-- If the handler returns silently, the continuation has strictly less fuel. -/
theorem transWithin_bind_guard_inv {n} {l : Label.{u,v} E} {t : CTree E B X}
    {k : X → CTree E B Y} {r} (h : transWithin n l (t >>= fun x ↦ .guard (k x)) r) :
    (¬ IsVal l ∧ ∃ q, trans l t q ∧ r = q >>= fun x ↦ .guard (k x)) ∨
      ∃ x m, m < n ∧ trans (.val x) t .stuck ∧ transWithin m l (k x) r := by
  unfold transWithin at h
  generalize ho : (t >>= fun x ↦ CTree.guard (k x)).head = o at h
  induction h generalizing t with
  | br x _ ih =>
    rcases head_bind_br_inv ho with ⟨_, _, he⟩ | ⟨g, hg, he⟩
    · cases he
    · rcases ih (t := g x) (by rw [he x]) with ⟨hl, q, hq, hr⟩ | ⟨z, m, hm, hz, hr⟩
      · exact .inl ⟨hl, q, (exposes_iff_head.2 hg).trans_iff.2 (.br x (trans_iff_headStep.1 hq)), hr⟩
      · exact .inr ⟨z, m, Nat.lt_succ_of_lt hm,
          (exposes_iff_head.2 hg).trans_iff.2 (.br x (trans_iff_headStep.1 hz)), hr⟩
  | guard h ih =>
    rcases head_bind_guard_inv ho with ⟨z, hz, he⟩ | ⟨a, ha, rfl⟩
    · cases he
      exact .inr ⟨z, _, Nat.lt_succ_self _, (exposes_iff_head.2 hz).trans_iff.2 .val, h⟩
    · rcases ih (t := a) rfl with ⟨hl, q, hq, hr⟩ | ⟨z, m, hm, hz, hr⟩
      · exact .inl ⟨hl, q, (exposes_iff_head.2 ha).trans_iff.2 (.guard (trans_iff_headStep.1 hq)), hr⟩
      · exact .inr ⟨z, m, Nat.lt_succ_of_lt hm,
          (exposes_iff_head.2 ha).trans_iff.2 (.guard (trans_iff_headStep.1 hz)), hr⟩
  | step =>
    rcases head_bind_step_inv ho with ⟨_, _, he⟩ | ⟨a, ha, rfl⟩
    · cases he
    · exact .inl ⟨isVal_tau, a, (exposes_iff_head.2 ha).trans_iff.2 .step, rfl⟩
  | obs x =>
    rcases head_bind_vis_inv ho with ⟨_, _, he⟩ | ⟨g, hg, he⟩
    · cases he
    · exact .inl ⟨isVal_obs, g x, (exposes_iff_head.2 hg).trans_iff.2 (.obs x), he x⟩
  | val => obtain ⟨_, _, he⟩ := head_bind_ret_inv ho; cases he

end Bounded

end CTree
