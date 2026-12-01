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
  | edge {t q z n} : Exposes t (.guard q) → GuardPath n q z → GuardPath (n+1) t z

def HeadAfter (n : Nat) (t : CTree.{u,v} E B X)
    (o : CTreeF.{u,v,_} E B X (CTree.{u,v} E B X)) : Prop :=
  ∃ z, GuardPath n t z ∧ Exposes z o

theorem HeadAfter.iff_head {n} {t : CTree.{u,v} E B X} {o} :
    HeadAfter n t o ↔ ∃ z, GuardPath n t z ∧ z.head = o := by
  simp only [HeadAfter, exposes_iff_head]

namespace GuardPath
variable {t q z w : CTree.{u,v} E B X} {n m : Nat}

theorem cons (h : t.head = .guard q) (p : GuardPath n q z) : GuardPath (n+1) t z :=
  .edge (exposes_iff_head.2 h) p

@[elab_as_elim] theorem induct
    {motive : ∀ n (t z : CTree.{u,v} E B X), GuardPath n t z → Prop}
    (nil : ∀ t, motive 0 t t (.nil t))
    (cons : ∀ {t q z n} (h : t.head = .guard q) (p : GuardPath n q z),
      motive n q z p → motive (n+1) t z (.cons h p))
    {n t z} (p : GuardPath n t z) : motive n t z p := by
  induction p with
  | nil => exact nil _
  | edge h p ih => exact cons h.head_eq p ih

@[simp] theorem zero_iff : GuardPath 0 t z ↔ t = z := by
  constructor
  · intro p; cases p; rfl
  · rintro rfl; exact .nil _

theorem succ_iff : GuardPath (n+1) t z ↔ ∃ q, t.head = .guard q ∧ GuardPath n q z := by
  constructor
  · intro p; cases p with | edge ho p => exact ⟨_, ho.head_eq, p⟩
  · rintro ⟨q, ho, p⟩; exact .cons ho p

theorem append (p : GuardPath n t q) (s : GuardPath m q z) : GuardPath (n+m) t z := by
  induction p with
  | nil => simpa using s
  | edge ho p ih => simpa [Nat.succ_add] using GuardPath.edge ho (ih s)

theorem compare (p : GuardPath n t z) (s : GuardPath m t w) :
    (∃ k, GuardPath k z w) ∨ ∃ k, GuardPath k w z := by
  induction p generalizing m w with
  | nil => exact .inl ⟨_, s⟩
  | edge ho p ih =>
    cases s with
    | nil => exact .inr ⟨_, .edge ho p⟩
    | edge hq s => cases CTreeF.guard.inj (ho.head_eq.symm.trans hq.head_eq); exact ih s

theorem transfer (p : GuardPath n t z) (ho : t.head = q.head) :
    ∃ w, GuardPath n q w ∧ z.head = w.head := by
  cases p with
  | nil => exact ⟨_, .nil _, ho⟩
  | edge hg tail => exact ⟨_, .cons (ho.symm.trans hg.head_eq) tail, rfl⟩

theorem map {F D : Effect.{u'}} {Y : Type (max u' v')}
    (p : GuardPath n t z) (f : CTree E B X → CTree.{u',v'} F D Y)
    (guard : ∀ {a b}, a.head = .guard b → (f a).head = .guard (f b)) :
    GuardPath n (f t) (f z) := by
  induction p with
  | nil => exact .nil _
  | edge h _ ih => exact .cons (guard h.head_eq) ih

end GuardPath

/-- Follow `n` actual guards, then compare the observed node including its residual trees. -/
def GuardPrefix (n : Nat) (t u : CTree.{u,v} E B X) : Prop :=
  ∃ z, GuardPath n t z ∧ SameHead z u

theorem GuardPrefix.iff_head {n} {t u : CTree.{u,v} E B X} :
    GuardPrefix n t u ↔ ∃ z, GuardPath n t z ∧ z.head = u.head := by
  simp only [GuardPrefix, sameHead_iff]

@[simp] theorem headAfter_head_iff {n} {t u : CTree.{u,v} E B X} :
    HeadAfter n t u.head ↔ GuardPrefix n t u :=
  HeadAfter.iff_head.trans GuardPrefix.iff_head.symm

theorem GuardPath.prefix {n} {t u : CTree.{u,v} E B X} (p : GuardPath n t u) :
    GuardPrefix n t u := ⟨_, p, fun _ => Iff.rfl⟩

namespace GuardPrefix
variable {t u z : CTree.{u,v} E B X} {n m : Nat}

theorem of_head (h : t.head = u.head) : GuardPrefix 0 t u := ⟨_, .nil _, sameHead_iff.2 h⟩

theorem refl (t : CTree.{u,v} E B X) : GuardPrefix 0 t t := of_head rfl

@[simp] theorem zero_iff : GuardPrefix 0 t u ↔ t.head = u.head := by
  simp [iff_head]

theorem cons (h : t.head = .guard u) (p : GuardPrefix n u z) : GuardPrefix (n+1) t z :=
  let ⟨v, path, head⟩ := p
  ⟨v, .cons h path, head⟩

theorem succ_iff : GuardPrefix (n+1) t u ↔ ∃ q, t.head = .guard q ∧ GuardPrefix n q u := by
  constructor
  · rintro ⟨v, path, head⟩
    obtain ⟨q, h, p⟩ := GuardPath.succ_iff.mp path
    exact ⟨q, h, v, p, head⟩
  · rintro ⟨q, h, p⟩; exact cons h p

theorem append (p : GuardPrefix n t u) (q : GuardPrefix m u z) : GuardPrefix (n+m) t z := by
  obtain ⟨a, pa, ha⟩ := iff_head.1 p
  obtain ⟨b, pb, hb⟩ := iff_head.1 q
  obtain ⟨c, pc, hc⟩ := pb.transfer ha.symm
  exact iff_head.2 ⟨c, pa.append pc, hc.symm.trans hb⟩

theorem head_eq (p : GuardPrefix n t u) (h : u.head = z.head) : GuardPrefix n t z :=
  let ⟨v, path, head⟩ := iff_head.1 p
  iff_head.2 ⟨v, path, head.trans h⟩

theorem at_head (p : GuardPrefix n t u) {o} (h : u.head = o) : GuardPrefix n t o.toTree :=
  p.head_eq (h.trans (head_toTree _).symm)

theorem snoc (p : GuardPrefix n t u) (h : u.head = .guard z) : GuardPrefix (n+1) t z :=
  p.append (cons h (refl _))

theorem guards (n : Nat) (t : CTree.{u,v} E B X) : GuardPrefix n (Tisl.guards n t) t := by
  induction n with
  | zero => exact refl _
  | succ n ih => exact cons rfl ih

theorem map {F D : Effect.{u'}} {Y : Type (max u' v')}
    (p : GuardPrefix n t u) (f : CTree E B X → CTree.{u',v'} F D Y)
    (head : ∀ {a b}, a.head = b.head → (f a).head = (f b).head)
    (guard : ∀ {a b}, a.head = .guard b → (f a).head = .guard (f b)) :
    GuardPrefix n (f t) (f u) :=
  let ⟨_, path, h⟩ := iff_head.1 p
  iff_head.2 ⟨_, path.map f guard, head h⟩

theorem bind (p : GuardPrefix n t u) (k : X → CTree E B Y) :
    GuardPrefix n (t >>= k) (u >>= k) :=
  p.map (· >>= k) (by intros; simp only [head_bind, *])
    (by intros; simp only [head_bind, *]; rfl)

theorem translate (p : GuardPrefix n t u) (f : (e : E.I) → (e' : F.I) × (F.O e' → E.O e)) :
    GuardPrefix n (CTree.translate f t) (CTree.translate f u) :=
  p.map (CTree.translate f) (by intros; simp only [head_translate, *])
    (by intros; simp only [head_translate, *])

theorem trans_iff (p : GuardPrefix n t u) {l : Label E} {v} : trans l t v ↔ trans l u v := by
  obtain ⟨q, path, head⟩ := iff_head.1 p
  have h : trans l t v ↔ trans l q v := by
    clear head p
    induction path with
    | nil => rfl
    | edge h _ ih => exact h.trans_iff.trans (Iff.trans ⟨trans_guard_inv, trans_guard⟩ ih)
  exact h.trans (trans_iff_of_head_eq head)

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
  ∀ n z, GuardPath n t z → ∃ q, Exposes z (.guard q)

namespace GuardDiverges
variable {t u : CTree.{u,v} E B X}

theorem iff_head : GuardDiverges t ↔ ∀ n z, GuardPath n t z → ∃ q, z.head = .guard q := by
  simp only [GuardDiverges, exposes_iff_head]

theorem tail (h : GuardDiverges t) (ho : t.head = .guard u) : GuardDiverges u :=
  fun n z p => h (n+1) z (.cons ho p)

theorem of_self_guard (h : t.head = .guard t) : GuardDiverges t := by
  intro n z p
  induction n generalizing z with
  | zero => cases GuardPath.zero_iff.mp p; exact ⟨_, exposes_iff_head.2 h⟩
  | succ n ih =>
    obtain ⟨q, hq, path⟩ := GuardPath.succ_iff.mp p
    cases CTreeF.guard.inj (h.symm.trans hq)
    exact ih _ path

theorem map {F D : Effect.{u'}} {Y : Type (max u' v')} (h : GuardDiverges t)
    (f : CTree E B X → CTree.{u',v'} F D Y)
    (guard : ∀ {a b}, a.head = .guard b → (f a).head = .guard (f b)) :
    GuardDiverges (f t) := by
  intro n z p
  induction n generalizing t z with
  | zero =>
    cases GuardPath.zero_iff.mp p
    obtain ⟨q, hq⟩ := h 0 _ (.nil _)
    exact ⟨_, exposes_iff_head.2 (guard hq.head_eq)⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := h 0 _ (.nil _)
    obtain ⟨b, hb, path⟩ := GuardPath.succ_iff.mp p
    cases CTreeF.guard.inj (hb.symm.trans (guard hq.head_eq))
    exact ih (h.tail hq.head_eq) _ path

theorem bind (h : GuardDiverges t) (k : X → CTree E B Y) : GuardDiverges (t >>= k) :=
  h.map (· >>= k) (by intros; simp only [head_bind, *]; rfl)

theorem lift (h : GuardDiverges t) : GuardDiverges (CTree.lift.{u,v,w} t) :=
  h.map CTree.lift (by intros; simp only [head_lift, *]; rfl)

theorem translate (h : GuardDiverges t) (f : (e : E.I) → (e' : F.I) × (F.O e' → E.O e)) :
    GuardDiverges (CTree.translate f t) :=
  h.map (CTree.translate f) (by intros; simp only [head_translate, *])

private theorem no_trans {l : Label E} {v : CTree E B X} {o}
    (d : HeadStep l o v) : ∀ a, GuardDiverges a → a.head = o → False := by
  induction d using HeadStep.induct with
  | guard _ ih =>
    intro a ha e
    obtain ⟨q, hq⟩ := ha 0 _ (.nil _)
    cases CTreeF.guard.inj (e.symm.trans hq.head_eq)
    exact ih _ (ha.tail hq.head_eq) rfl
  | _ =>
    intro a ha e
    obtain ⟨q, hq⟩ := ha 0 _ (.nil _)
    cases e.symm.trans hq.head_eq

theorem isStuck (h : GuardDiverges t) : CTree.isStuck t :=
  fun _ _ tr => no_trans (trans_iff_headStep.1 tr) t h rfl

theorem sbisim_spin (h : GuardDiverges t) : t ~ (CTree.spin : CTree E B X) :=
  sbisim_unfold.2 (isStuck_sb h.isStuck spin_isStuck)

end GuardDiverges

theorem isStuck_of_self_guard {t : CTree.{u,v} E B X} (h : t.head = .guard t) : isStuck t :=
  (GuardDiverges.of_self_guard h).isStuck

-- Not ported: `guard_equ_node`, `vis_equ_node` (`congrArg` on equality); `desobs` (Ltac);
-- `put`/`get` (the ctrees `CTree.put`/`CTree.get` are used).

end Tisl
