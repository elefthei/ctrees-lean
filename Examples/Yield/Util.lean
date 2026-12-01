/- SPDX-License-Identifier: MIT -/
module

public import CTree
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Visibility, thread vectors and permutations (← Yield/Util.v). -/

@[expose] public section
namespace Examples.Yield
open Event CTree

section Visibility
universe u v
variable {E : Effect.{u}} {R : Type (max u v)} {t t₂ : CTree.{u,v} E voidE R}

private theorem visible_bisim {a : CTree E voidE R} (h : visible t a) : t ~ a := by
  induction h with
  | @br _ c => exact nomatch c
  | guard he _ ih => exact sbisim_trans (sbisim_of_head he.head_eq) (sb_guard_l ih)
  | step he | vis he | ret he => exact sbisim_of_head he.head_eq

private theorem visible_of_obs {e : E.I} {x : E.O e} {r : CTree.{u,v} E voidE R}
    (h : CTree.trans (.obs e x) t r) : ∃ k, visible t (.vis e k) := by
  rw [trans_iff_headStep] at h
  generalize hl : (Label.obs e x : Label.{u,v} E) = l at h
  generalize he : t.head = o at h
  induction h using HeadStep.induct generalizing t with
  | @br c => exact nomatch c
  | guard _ ih =>
    obtain ⟨k, hk⟩ := ih hl rfl
    exact ⟨k, .guard (exposes_iff_head.2 he) hk⟩
  | obs y => cases hl; exact ⟨_, .vis (exposes_iff_head.2 he)⟩
  | step | val => cases hl

variable {e : E.I} [Inhabited (E.O e)] {k₁ : E.O e → CTree.{u,v} E voidE R}

theorem sbisim_vis_visible (h : CTree.vis e k₁ ~ t₂) :
    ∃ k₂, visible t₂ (.vis e k₂) ∧ ∀ x, k₁ x ~ k₂ x := by
  obtain ⟨_, _, ht, _, rfl⟩ := (sbisim_unfold.1 h).1 _ _ (trans_vis default k₁)
  obtain ⟨k₂, hv⟩ := visible_of_obs ht
  exact ⟨k₂, hv, sbisim_vis_inv (sbisim_trans h (visible_bisim hv))⟩

theorem sbisim_visible (h : t ~ t₂) (hv : visible t (.vis e k₁)) :
    ∃ k₂, visible t₂ (.vis e k₂) ∧ ∀ x, k₁ x ~ k₂ x :=
  sbisim_vis_visible (sbisim_trans (sbisim_symm (visible_bisim hv)) h)
end Visibility

variable {α : Type*} {n : Nat}

def remove_vec (v : Fin (n+1) → α) (i : Fin (n+1)) := Fin.removeNth i v
def replace_vec (v : Fin n → α) (i : Fin n) (t : α) := Function.update v i t
def cons_vec (t : α) (v : Fin n → α) : Fin (n+1) → α := Fin.cons t v

theorem replace_vec_unary (t₁ t₂ : α) : replace_vec (fun _ : Fin 1 ↦ t₁) 0 t₂ = fun _ ↦ t₂ := by
  funext i; obtain rfl := Subsingleton.elim i 0; simp [replace_vec]

theorem replace_vec_twice (v : Fin n → α) (i : Fin n) (t₁ t₂ : α) :
    replace_vec (replace_vec v i t₁) i t₂ = replace_vec v i t₂ := by simp [replace_vec]

@[simp] theorem replace_vec_eq (v : Fin n → α) (i : Fin n) (t : α) : replace_vec v i t i = t := by
  simp [replace_vec]

theorem replace_vec_neq (v : Fin n → α) (i j : Fin n) (t : α) (h : i ≠ j) :
    replace_vec v i t j = v j := Function.update_of_ne h.symm ..

theorem remove_vec_replace_vec_eq (v : Fin (n+1) → α) (i : Fin (n+1)) (t : α) :
    remove_vec v i = remove_vec (replace_vec v i t) i := by
  funext j
  exact (replace_vec_neq v i (i.succAbove j) t (Fin.succAbove_ne i j).symm).symm

theorem remove_vec_cons_1 (t₁ t₂ : α) :
    remove_vec (cons_vec t₁ (fun _ : Fin 1 ↦ t₂)) 0 = fun _ ↦ t₂ := by
  funext j; obtain rfl := Subsingleton.elim j 0; rfl

theorem remove_vec_cons_2 (t₁ t₂ : α) :
    remove_vec (cons_vec t₁ (fun _ : Fin 1 ↦ t₂)) 1 = fun _ ↦ t₁ := by
  funext j; obtain rfl := Subsingleton.elim j 0; rfl

theorem replace_vec_cons_1 (t₁ t₂ t : α) :
    replace_vec (cons_vec t₁ (fun _ : Fin 1 ↦ t₂)) 0 t = cons_vec t (fun _ ↦ t₂) := by
  funext j; refine Fin.cases ?_ (fun _ ↦ ?_) j <;> rfl

theorem replace_vec_cons_2 (t₁ t₂ t : α) :
    replace_vec (cons_vec t₁ (fun _ : Fin 1 ↦ t₂)) 1 t = cons_vec t₁ (fun _ ↦ t) := by
  funext j; refine Fin.cases rfl (fun i ↦ ?_) j
  obtain rfl := Subsingleton.elim i 0
  rfl

def cons_permutation (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  (finSuccEquiv n).trans (p.optionCongr.trans (finSuccEquiv n).symm)

@[simp] theorem cons_permutation_zero (p : Equiv.Perm (Fin n)) : cons_permutation p 0 = 0 := by
  simp [cons_permutation]

@[simp] theorem cons_permutation_succ (p : Equiv.Perm (Fin n)) (i : Fin n) :
    cons_permutation p i.succ = (p i).succ := by simp [cons_permutation]

def remove_at_permutation (p : Equiv.Perm (Fin (n+1))) (r : Fin (n+1)) : Equiv.Perm (Fin n) :=
  (finSuccAboveEquiv r).trans ((p.subtypeEquiv (fun j ↦ show j ≠ r ↔ p j ≠ p r from
    p.injective.ne_iff.symm)).trans
    (finSuccAboveEquiv (p r)).symm)

theorem remove_at_permutation_succAbove (p : Equiv.Perm (Fin (n+1))) (r : Fin (n+1)) (j : Fin n) :
    (p r).succAbove (remove_at_permutation p r j) = p (r.succAbove j) :=
  congrArg Subtype.val ((finSuccAboveEquiv (p r)).apply_symm_apply
    ⟨p (r.succAbove j), p.injective.ne (r.succAbove_ne j)⟩)

theorem remove_at_permutation_vectors {E B : Effect.{u}} {X : Type (max u v)}
    {v₁ v₂ : Fin (n+1) → CTree.{u,v} E B X} (p : Equiv.Perm (Fin (n+1))) (r : Fin (n+1))
    (h : ∀ i, v₁ i ~ v₂ (p i)) (j : Fin n) :
    remove_vec v₁ r j ~ remove_vec v₂ (p r) (remove_at_permutation p r j) := by
  change v₁ (r.succAbove j) ~ v₂ ((p r).succAbove _)
  rw [remove_at_permutation_succAbove]
  exact h _

end Examples.Yield
