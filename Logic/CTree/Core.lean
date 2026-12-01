/- SPDX-License-Identifier: MIT -/
module

public import CTree
public import Logic.CTree.SBisimGrind

/-!
# TICL-side ctree core

Loop combinators, handler sums, iterated guards and the facts about silent divergence used by the
TICL ctree layer (← `CTree/Core.v`, `CTree/Events/State.v`).
-/

@[expose] public section
namespace Tisl
open CTree
open Event (Effect)

variable {E F B : Effect.{u}} {X Y : Type (max u v)}

/-- Rocq `fin' n`. -/
abbrev fin' (n : Nat) := Fin (n + 1)

/-- Continue an `iter` loop (Rocq `continue`). -/
def continue_ : CTree.{_,0} E B (PUnit.{u + 1} ⊕ PUnit.{u + 1}) := pure (.inl ⟨⟩)
/-- Exit an `iter` loop (Rocq `break`). -/
def break_ : CTree.{_,0} E B (PUnit.{u + 1} ⊕ PUnit.{u + 1}) := pure (.inr ⟨⟩)

/-- Run `b i`, `b (i+1)`, … forever (Rocq `for i to ∞ b`). -/
def forever_from {E B : Effect.{0}} (b : Nat → CTree.{_,0} E B PUnit) (i : Nat) : CTree.{_,0} E B Nat :=
  CTree.forever (fun x => b x >>= fun _ => pure (x + 1)) i

/-- Repeat `b` until it breaks (Rocq `loop b`). -/
def loop (b : CTree.{_,0} E B (PUnit.{u + 1} ⊕ PUnit.{u + 1})) : CTree.{_,0} E B PUnit.{u + 1} :=
  CTree.iter (PUnit.unit : PUnit.{u+1}) fun _ => b

/-- `n` administrative guards in front of `t`. -/
def guards : Nat → CTree.{u,v} E B X → CTree.{u,v} E B X
  | 0, t => t
  | n + 1, t => .guard (guards n t)

@[simp] theorem guards_zero (t : CTree.{u,v} E B X) : guards 0 t = t := rfl
@[simp] theorem guards_succ (n : Nat) (t : CTree.{u,v} E B X) :
    guards (n + 1) t = .guard (guards n t) := rfl

@[grind =] theorem bind_guards (n : Nat) (t : CTree.{u,v} E B X) (k : X → CTree.{u,v} E B Y) :
    (guards n t >>= k) = guards n (t >>= k) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

open CTree.FixedPoint in
@[grind .] theorem guards_sbisim (n : Nat) (t : CTree.{u,v} E B X) : guards n t ~ t := by
  induction n with
  | zero => exact sbisim_refl t
  | succ n ih => exact sb_guard_l ih

@[grind =] theorem translate_guards (f : (e : E.I) → (e' : F.I) × (F.O e' → E.O e)) (k : Nat)
    (t : CTree.{u,v} E B X) : translate f (guards k t) = guards k (translate f t) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- Follow exactly `n` observed guards, retaining the actual child at each edge. -/
inductive GuardPath : Nat → CTree.{u,v} E B X → CTree.{u,v} E B X → Prop
  | nil (t) : GuardPath 0 t t
  | cons {t q z n} : t.observe = .guard q → GuardPath n q z → GuardPath (n+1) t z

def HeadAfter (n : Nat) (t : CTree.{u,v} E B X)
    (o : CTreeF.{u,v,_} E B X (CTree.{u,v} E B X)) : Prop :=
  ∃ z, GuardPath n t z ∧ z.observe = o

namespace GuardPath
variable {t q z w : CTree.{u,v} E B X} {n m : Nat}

@[simp] theorem zero_iff : GuardPath 0 t z ↔ t = z := by
  constructor
  · intro p; cases p; rfl
  · rintro rfl; exact .nil _

theorem succ_iff : GuardPath (n+1) t z ↔ ∃ q, t.observe = .guard q ∧ GuardPath n q z := by
  constructor
  · intro p; cases p with | cons ho p => exact ⟨_, ho, p⟩
  · rintro ⟨q, ho, p⟩; exact .cons ho p

theorem append (p : GuardPath n t q) (s : GuardPath m q z) : GuardPath (n+m) t z := by
  induction p with
  | nil => simpa using s
  | cons ho p ih => simpa [Nat.succ_add] using GuardPath.cons ho (ih s)

theorem compare (p : GuardPath n t z) (s : GuardPath m t w) :
    (∃ k, GuardPath k z w) ∨ ∃ k, GuardPath k w z := by
  induction p generalizing m w with
  | nil => exact .inl ⟨_, s⟩
  | cons ho p ih =>
    cases s with
    | nil => exact .inr ⟨_, .cons ho p⟩
    | cons hq s => cases CTreeF.guard.inj (ho.symm.trans hq); exact ih s

theorem transfer (p : GuardPath n t z) (ho : t.observe = q.observe) :
    ∃ w, GuardPath n q w ∧ z.observe = w.observe := by
  cases p with
  | nil => exact ⟨_, .nil _, ho⟩
  | cons hg tail => exact ⟨_, .cons (ho.symm.trans hg) tail, rfl⟩

theorem map {F D : Effect.{u'}} {Y : Type (max u' v')}
    (p : GuardPath n t z) (f : CTree E B X → CTree.{u',v'} F D Y)
    (guard : ∀ {a b}, a.observe = .guard b → (f a).observe = .guard (f b)) :
    GuardPath n (f t) (f z) := by
  induction p with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (guard h) ih

end GuardPath

/-- Follow `n` actual guards, then compare the observed node including its residual trees. -/
def GuardPrefix (n : Nat) (t u : CTree.{u,v} E B X) := HeadAfter n t u.observe

theorem GuardPath.prefix {n} {t u : CTree.{u,v} E B X} (p : GuardPath n t u) :
    GuardPrefix n t u := ⟨_, p, rfl⟩

namespace GuardPrefix
variable {t u z : CTree.{u,v} E B X} {n m : Nat}

theorem of_observe (h : t.observe = u.observe) : GuardPrefix 0 t u := ⟨_, .nil _, h⟩

theorem refl (t : CTree.{u,v} E B X) : GuardPrefix 0 t t := of_observe rfl

@[simp] theorem zero_iff : GuardPrefix 0 t u ↔ t.observe = u.observe := by
  simp [GuardPrefix, HeadAfter]

theorem cons (h : t.observe = .guard u) (p : GuardPrefix n u z) : GuardPrefix (n+1) t z :=
  let ⟨v, path, head⟩ := p
  ⟨v, .cons h path, head⟩

theorem succ_iff : GuardPrefix (n+1) t u ↔ ∃ q, t.observe = .guard q ∧ GuardPrefix n q u := by
  constructor
  · rintro ⟨v, path, head⟩
    obtain ⟨q, h, p⟩ := GuardPath.succ_iff.mp path
    exact ⟨q, h, v, p, head⟩
  · rintro ⟨q, h, p⟩; exact cons h p

theorem append (p : GuardPrefix n t u) (q : GuardPrefix m u z) : GuardPrefix (n+m) t z := by
  obtain ⟨a, pa, ha⟩ := p
  obtain ⟨b, pb, hb⟩ := q
  obtain ⟨c, pc, hc⟩ := pb.transfer ha.symm
  exact ⟨c, pa.append pc, hc.symm.trans hb⟩

theorem head_eq (p : GuardPrefix n t u) (h : u.observe = z.observe) : GuardPrefix n t z :=
  let ⟨v, path, head⟩ := p
  ⟨v, path, head.trans h⟩

theorem at_head (p : GuardPrefix n t u) {o} (h : u.observe = o) : GuardPrefix n t o.toTree :=
  p.head_eq (h.trans (observe_toTree _).symm)

theorem snoc (p : GuardPrefix n t u) (h : u.observe = .guard z) : GuardPrefix (n+1) t z :=
  p.append (cons h (refl _))

theorem guards (n : Nat) (t : CTree.{u,v} E B X) : GuardPrefix n (Tisl.guards n t) t := by
  induction n with
  | zero => exact refl _
  | succ n ih => exact cons rfl ih

theorem map {F D : Effect.{u'}} {Y : Type (max u' v')}
    (p : GuardPrefix n t u) (f : CTree E B X → CTree.{u',v'} F D Y)
    (head : ∀ {a b}, a.observe = b.observe → (f a).observe = (f b).observe)
    (guard : ∀ {a b}, a.observe = .guard b → (f a).observe = .guard (f b)) :
    GuardPrefix n (f t) (f u) :=
  let ⟨_, path, h⟩ := p
  ⟨_, path.map f guard, head h⟩

theorem bind (p : GuardPrefix n t u) (k : X → CTree E B Y) :
    GuardPrefix n (t >>= k) (u >>= k) :=
  p.map (· >>= k) (by intros; simp only [observe_bind, *])
    (by intros; simp only [observe_bind, *]; rfl)

theorem translate (p : GuardPrefix n t u) (f : (e : E.I) → (e' : F.I) × (F.O e' → E.O e)) :
    GuardPrefix n (CTree.translate f t) (CTree.translate f u) :=
  p.map (CTree.translate f) (by intros; simp only [observe_translate, *])
    (by intros; simp only [observe_translate, *])

theorem trans_iff (p : GuardPrefix n t u) {l : Label E} {v} : trans l t v ↔ trans l u v := by
  obtain ⟨q, path, head⟩ := p
  have h : trans l t v ↔ trans l q v := by
    clear head
    induction path with
    | nil => rfl
    | @cons t q z n h _ ih =>
      exact (trans_iff_of_observe_eq (t' := .guard q) h).trans (Iff.trans ⟨trans_guard_inv, trans_guard⟩ ih)
  exact h.trans (trans_iff_of_observe_eq head)

theorem sbisim (p : GuardPrefix n t u) : t ~ u :=
  sbisim_unfold.2 ⟨fun l v h => ⟨l, v, p.trans_iff.mp h, sbisim_refl _, rfl⟩,
    fun l v h => ⟨l, v, p.trans_iff.mpr h, sbisim_refl _, rfl⟩⟩

end GuardPrefix

/-- Pure silent divergence is preserved by sequencing. -/
theorem bind_spin (k : X → CTree.{u,v} E B Y) : ((CTree.spin : CTree.{u,v} E B X) >>= k) = CTree.spin :=
  spin_bind k

/-- Pure silent divergence is preserved by event relabelling. -/
theorem translate_spin (f : (e : E.I) → (e' : F.I) × (F.O e' → E.O e)) :
    translate f (CTree.spin : CTree.{u,v} E B X) = CTree.spin := rfl

/-- Every finite guard path still exposes a guard at its endpoint. -/
def GuardDiverges (t : CTree.{u,v} E B X) : Prop :=
  ∀ n z, GuardPath n t z → ∃ q, z.observe = .guard q

namespace GuardDiverges
variable {t u : CTree.{u,v} E B X}

theorem tail (h : GuardDiverges t) (ho : t.observe = .guard u) : GuardDiverges u :=
  fun n z p => h (n+1) z (.cons ho p)

theorem of_self_guard (h : t.observe = .guard t) : GuardDiverges t := by
  intro n z p
  induction n generalizing z with
  | zero => cases GuardPath.zero_iff.mp p; exact ⟨_, h⟩
  | succ n ih =>
    obtain ⟨q, hq, path⟩ := GuardPath.succ_iff.mp p
    cases CTreeF.guard.inj (h.symm.trans hq)
    exact ih _ path

theorem map {F D : Effect.{u'}} {Y : Type (max u' v')} (h : GuardDiverges t)
    (f : CTree E B X → CTree.{u',v'} F D Y)
    (guard : ∀ {a b}, a.observe = .guard b → (f a).observe = .guard (f b)) :
    GuardDiverges (f t) := by
  intro n z p
  induction n generalizing t z with
  | zero =>
    cases GuardPath.zero_iff.mp p
    obtain ⟨q, hq⟩ := h 0 _ (.nil _)
    exact ⟨_, guard hq⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := h 0 _ (.nil _)
    obtain ⟨b, hb, path⟩ := GuardPath.succ_iff.mp p
    cases CTreeF.guard.inj (hb.symm.trans (guard hq))
    exact ih (h.tail hq) _ path

theorem bind (h : GuardDiverges t) (k : X → CTree E B Y) : GuardDiverges (t >>= k) :=
  h.map (· >>= k) (by intros; simp only [observe_bind, *]; rfl)

theorem lift (h : GuardDiverges t) : GuardDiverges (CTree.lift.{u,v,w} t) :=
  h.map CTree.lift (by intros; simp only [observe_lift, *]; rfl)

theorem translate (h : GuardDiverges t) (f : (e : E.I) → (e' : F.I) × (F.O e' → E.O e)) :
    GuardDiverges (CTree.translate f t) :=
  h.map (CTree.translate f) (by intros; simp only [observe_translate, *])

private theorem no_trans {l : Label E} {v : CTree E B X} {o}
    (d : Trans_ l o v) : ∀ a, GuardDiverges a → a.observe = o → False := by
  induction d with
  | guard _ ih =>
    intro a ha e
    obtain ⟨q, hq⟩ := ha 0 _ (.nil _)
    cases CTreeF.guard.inj (e.symm.trans hq)
    exact ih _ (ha.tail hq) rfl
  | _ =>
    intro a ha e
    obtain ⟨q, hq⟩ := ha 0 _ (.nil _)
    cases e.symm.trans hq

theorem isStuck (h : GuardDiverges t) : CTree.isStuck t :=
  fun _ _ tr => no_trans tr t h rfl

theorem sbisim_spin (h : GuardDiverges t) : t ~ (CTree.spin : CTree E B X) :=
  sbisim_unfold.2 (isStuck_sb h.isStuck spin_isStuck)

end GuardDiverges

theorem isStuck_of_self_guard {t : CTree.{u,v} E B X} (h : t.observe = .guard t) : isStuck t :=
  (GuardDiverges.of_self_guard h).isStuck

-- Not ported: `guard_equ_node`, `vis_equ_node` (`congrArg` on equality); `desobs` (Ltac);
-- `put`/`get` (the ctrees `CTree.put`/`CTree.get` are used).

end Tisl
