/- SPDX-License-Identifier: MIT -/
module

public import CTree.Core.Utils
public import CTree.Core.Index

/-!
# Choice trees

`CTree E B R` is inductive syntax with an explicit `iter` constructor for loops.
`observe` computes one layer, unfolding loops only far enough to expose a node.
Equality compares syntax; equal observations also identify the exact residual trees.
-/

@[expose] public section
universe u v w w'
namespace CTree
open Event (Effect Subeffect)

inductive CTree (E B : Effect.{u}) : Type (max u v) → Type (max u v + 1) where
  | ret {R : Type (max u v)} (r : R) : CTree E B R
  | stuck {R : Type (max u v)} : CTree E B R
  | step {R : Type (max u v)} (t : CTree E B R) : CTree E B R
  | guard {R : Type (max u v)} (t : CTree E B R) : CTree E B R
  | vis {R : Type (max u v)} (e : E.I) (k : E.O e → CTree E B R) : CTree E B R
  | br {R : Type (max u v)} (c : B.I) (k : B.O c → CTree E B R) : CTree E B R
  | iter {R I : Type (max u v)} (i : I) (step : I → CTree E B (I ⊕ R)) : CTree E B R

/-- One observable layer; `iter` never appears here. -/
inductive CTreeF (E B : Effect.{u}) (R : Type (max u v)) (X : Type w) : Type (max u v w) where
  | ret (r : R)
  | stuck
  | step (t : X)
  | guard (t : X)
  | vis (e : E.I) (k : E.O e → X)
  | br (c : B.I) (k : B.O c → X)

variable {E B : Effect.{u}} {R S I : Type (max u v)}

/-- A branching whose every branch first takes an observable step. -/
def CTree.brS (c : B.I) (k : B.O c → CTree E B R) : CTree E B R := .br c fun x => .step (k x)

theorem brS_eq (c : B.I) (k : B.O c → CTree E B R) :
    CTree.brS c k = .br c fun x => .step (k x) := rfl

def CTree.map {R S : Type (max u v)} (f : R → S) : CTree E B R → CTree E B S
  | .ret r => .ret (f r)
  | .stuck => .stuck
  | .step t => .step (map f t)
  | .guard t => .guard (map f t)
  | .vis e h => .vis e fun x => map f (h x)
  | .br c h => .br c fun x => map f (h x)
  | .iter i s => .iter i fun j => map (Sum.map id f) (s j)

/-- Continuation used by `bind` inside a loop body. -/
def CTree.bindK (k : R → CTree E B S) : I ⊕ R → CTree.{u,v} E B (I ⊕ S)
  | .inl j => .ret (.inl j)
  | .inr r => map .inr (k r)

/-- Monadic composition by structural recursion on the syntax. -/
def CTree.bind {R S : Type (max u v)} : CTree E B R → (R → CTree E B S) → CTree E B S
  | .ret r, k => k r
  | .stuck, _ => .stuck
  | .step t, k => .step (bind t k)
  | .guard t, k => .guard (bind t k)
  | .vis e h, k => .vis e fun x => bind (h x) k
  | .br c h, k => .br c fun x => bind (h x) k
  | .iter i s, k => .iter i fun j => bind (s j) (bindK k)

/-- One loop turn guards a back edge and returns an exit value directly. -/
def CTree.iterK (s : I → CTree.{u,v} E B (I ⊕ R)) : I ⊕ R → CTree E B R
  | .inl j => .guard (.iter j s)
  | .inr r => .ret r

def CTree.observeIter (s : I → CTree.{u,v} E B (I ⊕ R)) :
    CTreeF.{u,v,_} E B (I ⊕ R) (CTree.{u,v} E B (I ⊕ R)) → CTreeF E B R (CTree E B R)
  | .ret (.inl j) => .guard (.iter j s)
  | .ret (.inr r) => .ret r
  | .stuck => .stuck
  | .step t => .step (bind t (iterK s))
  | .guard t => .guard (bind t (iterK s))
  | .vis e h => .vis e fun x => bind (h x) (iterK s)
  | .br c h => .br c fun x => bind (h x) (iterK s)

def CTree.observe {R : Type (max u v)} : CTree E B R → CTreeF E B R (CTree E B R)
  | .ret r => .ret r
  | .stuck => .stuck
  | .step t => .step t
  | .guard t => .guard t
  | .vis e k => .vis e k
  | .br c k => .br c k
  | .iter i s => observeIter s (observe (s i))

/-- The tree whose single observed layer is `o`. -/
def CTreeF.toTree : CTreeF E B R (CTree E B R) → CTree E B R
  | .ret r => .ret r
  | .stuck => .stuck
  | .step t => .step t
  | .guard t => .guard t
  | .vis e k => .vis e k
  | .br c k => .br c k

@[simp] theorem observe_toTree (o : CTreeF E B R (CTree E B R)) : o.toTree.observe = o := by
  cases o <;> rfl

instance : Monad (CTree.{u,v} E B) where
  pure := CTree.ret
  bind := CTree.bind
  map := CTree.map

@[simp] theorem ret_eq_pure (r : R) : (CTree.ret r : CTree E B R) = pure r := rfl
@[simp] theorem bind_eq (t : CTree E B R) (k : R → CTree E B S) : CTree.bind t k = t >>= k := rfl

@[simp] theorem map_eq (f : R → S) (t : CTree E B R) : CTree.map f t = f <$> t := rfl

@[simp] theorem pure_bind' (r : R) (k : R → CTree E B S) : pure r >>= k = k r := rfl
@[simp] theorem stuck_bind (k : R → CTree E B S) : CTree.stuck >>= k = .stuck := rfl
@[simp] theorem step_bind (t : CTree E B R) (k : R → CTree E B S) :
    t.step >>= k = .step (t >>= k) := rfl
@[simp] theorem guard_bind (t : CTree E B R) (k : R → CTree E B S) :
    t.guard >>= k = .guard (t >>= k) := rfl
@[simp] theorem vis_bind (e : E.I) (h : E.O e → CTree E B R) (k : R → CTree E B S) :
    CTree.vis e h >>= k = .vis e fun x => h x >>= k := rfl
@[simp] theorem br_bind (c : B.I) (h : B.O c → CTree E B R) (k : R → CTree E B S) :
    CTree.br c h >>= k = .br c fun x => h x >>= k := rfl
@[simp] theorem brS_bind (c : B.I) (h : B.O c → CTree E B R) (k : R → CTree E B S) :
    CTree.brS c h >>= k = .brS c fun x => h x >>= k := rfl
@[simp] theorem iter_bind (i : I) (s : I → CTree E B (I ⊕ R)) (k : R → CTree E B S) :
    CTree.iter i s >>= k = .iter i fun j => s j >>= CTree.bindK k := rfl

@[simp] theorem map_stuck (f : R → S) : f <$> (CTree.stuck : CTree E B R) = .stuck := rfl
@[simp] theorem map_step (f : R → S) (t : CTree E B R) : f <$> t.step = (f <$> t).step := rfl
@[simp] theorem map_guard (f : R → S) (t : CTree E B R) : f <$> t.guard = (f <$> t).guard := rfl
@[simp] theorem map_vis (f : R → S) (e : E.I) (h : E.O e → CTree E B R) :
    f <$> CTree.vis e h = .vis e fun x => f <$> h x := rfl
@[simp] theorem map_br (f : R → S) (c : B.I) (h : B.O c → CTree E B R) :
    f <$> CTree.br c h = .br c fun x => f <$> h x := rfl
@[simp] theorem map_brS (f : R → S) (c : B.I) (h : B.O c → CTree E B R) :
    f <$> CTree.brS c h = .brS c fun x => f <$> h x := rfl
@[simp] theorem map_iter (f : R → S) (i : I) (s : I → CTree E B (I ⊕ R)) :
    f <$> CTree.iter i s = .iter i fun j => Sum.map id f <$> s j := rfl

variable {T : Type (max u v)}

theorem map_id (t : CTree E B R) : id <$> t = t := by
  change CTree.map id t = t
  induction t <;> simp only [CTree.map, Sum.map_id_id, id, *]

theorem map_map (f : R → S) (g : S → T) (t : CTree E B R) :
    g <$> (f <$> t) = (g ∘ f) <$> t := by
  change CTree.map g (CTree.map f t) = CTree.map (g ∘ f) t
  induction t generalizing S T <;> simp only [CTree.map, Function.comp_apply, *]
  case iter i s ih =>
    congr 1; funext j; congr 1; funext x; cases x <;> rfl

theorem bind_map (f : R → S) (t : CTree E B R) (k : S → CTree E B T) :
    (f <$> t) >>= k = t >>= (k ∘ f) := by
  change CTree.bind (CTree.map f t) k = CTree.bind t (k ∘ f)
  induction t generalizing S T <;> simp only [CTree.map, CTree.bind, Function.comp_apply, *]
  case iter i s ih =>
    congr 1; funext j; congr 1; funext x; cases x <;> rfl

theorem map_bind (f : S → T) (t : CTree E B R) (k : R → CTree E B S) :
    f <$> (t >>= k) = t >>= fun x => f <$> k x := by
  change CTree.map f (CTree.bind t k) = CTree.bind t (fun x => CTree.map f (k x))
  induction t generalizing S T <;> simp only [CTree.map, CTree.bind, *]
  case iter i s ih =>
    congr 1; funext j; congr 1; funext x; cases x with
    | inl => rfl
    | inr r => simp only [CTree.bindK, map_eq, map_map]; rfl

theorem bind_pure (t : CTree E B R) : t >>= pure = t := by
  change CTree.bind t CTree.ret = t
  induction t <;> simp only [CTree.bind, *]
  case iter i s ih =>
    congr 1; funext j
    apply Eq.trans _ (ih j)
    congr 1; funext x; cases x <;> rfl

theorem bind_assoc (t : CTree E B R) (k : R → CTree E B S) (h : S → CTree E B T) :
    (t >>= k) >>= h = t >>= fun x => k x >>= h := by
  change CTree.bind (CTree.bind t k) h = CTree.bind t (fun x => CTree.bind (k x) h)
  induction t generalizing S T <;> simp only [CTree.bind, *]
  case iter i s ih =>
    congr 1; funext j; congr 1; funext x; cases x with
    | inl => rfl
    | inr r => simp only [CTree.bindK, map_eq, bind_eq, bind_map, map_bind]; rfl

theorem map_eq_bind_pure (f : R → S) (t : CTree E B R) :
    f <$> t = t >>= fun x => pure (f x) := by
  change CTree.map f t = CTree.bind t (fun x => CTree.ret (f x))
  induction t generalizing S <;> simp only [CTree.map, CTree.bind, *]
  case iter i s ih =>
    congr 1; funext j; congr 1; funext x; cases x <;> rfl

instance : LawfulMonad (CTree.{u,v} E B) :=
  LawfulMonad.mk' _ map_id (fun _ _ => rfl) bind_assoc
    (bind_pure_comp := fun f t => (map_eq_bind_pure f t).symm)

@[simp] theorem ret_eq_ret_iff {r s : R} : (CTree.ret r : CTree E B R) = .ret s ↔ r = s :=
  by simp only [CTree.ret.injEq]
@[simp] theorem step_eq_step_iff {t u : CTree E B R} : t.step = u.step ↔ t = u := by simp
@[simp] theorem guard_eq_guard_iff {t u : CTree E B R} : t.guard = u.guard ↔ t = u := by simp
@[simp] theorem vis_eq_vis_iff {e : E.I} {k h : E.O e → CTree E B R} :
    CTree.vis e k = .vis e h ↔ k = h := by simp
@[simp] theorem br_eq_br_iff {c : B.I} {k h : B.O c → CTree E B R} :
    CTree.br c k = .br c h ↔ k = h := by simp

@[simp] theorem observe_ret (r : R) : (CTree.ret r : CTree E B R).observe = .ret r := rfl
@[simp] theorem observe_pure (r : R) : (pure r : CTree E B R).observe = .ret r := rfl
@[simp] theorem observe_stuck : (CTree.stuck : CTree E B R).observe = .stuck := rfl
@[simp] theorem observe_step (t : CTree E B R) : t.step.observe = .step t := rfl
@[simp] theorem observe_guard (t : CTree E B R) : t.guard.observe = .guard t := rfl
@[simp] theorem observe_vis (e : E.I) (k : E.O e → CTree E B R) : (CTree.vis e k).observe = .vis e k := rfl
@[simp] theorem observe_br (c : B.I) (k : B.O c → CTree E B R) : (CTree.br c k).observe = .br c k := rfl
@[simp] theorem observe_brS (c : B.I) (k : B.O c → CTree E B R) :
    (CTree.brS c k).observe = .br c fun x => .step (k x) := rfl

def CTreeF.map {S : Type (max u v')} {X : Type w} {Y : Type w'} (f : R → S) (g : X → Y) :
    CTreeF E B R X → CTreeF E B S Y
  | .ret r => .ret (f r)
  | .stuck => .stuck
  | .step t => .step (g t)
  | .guard t => .guard (g t)
  | .vis e h => .vis e fun x => g (h x)
  | .br c h => .br c fun x => g (h x)

def CTreeF.bind (o : CTreeF E B R (CTree E B R)) (k : R → CTree E B S) :
    CTreeF E B S (CTree E B S) :=
  match o with
  | .ret r => (k r).observe
  | .stuck => .stuck
  | .step t => .step (t >>= k)
  | .guard t => .guard (t >>= k)
  | .vis e h => .vis e fun x => h x >>= k
  | .br c h => .br c fun x => h x >>= k

/-- An event of a sub-interface `E₁ -< E`. -/
def CTree.vis' {E₁ : Effect.{u}} [E₁ -< E] (e : E₁.I) (k : E₁.O e → CTree E B R) :
    CTree E B R :=
  .vis (Subeffect.map e).1 fun x => k ((Subeffect.map e).2 x)

/-- A branching over a sub-interface `B₁ -< B`. -/
def CTree.br' {B₁ : Effect.{u}} [B₁ -< B] (c : B₁.I) (k : B₁.O c → CTree E B R) :
    CTree E B R :=
  .br (Subeffect.map c).1 fun x => k ((Subeffect.map c).2 x)

/-- A branching over a sub-interface `B₁ -< B` whose branches first take a step. -/
def CTree.brS' {B₁ : Effect.{u}} [B₁ -< B] (c : B₁.I) (k : B₁.O c → CTree E B R) :
    CTree E B R :=
  .br' c fun x => .step (k x)

/-- A subeffect embedding whose answer conversion is surjective, as for Rocq's `-<` (which
preserves answer types): every answer of the sub-interface is reachable. Needed to show that every
branch of an injected branching (`br'`, `br2`, …) is taken. -/
class LawfulSubeffect (E₁ E₂ : Effect.{u}) [E₁ -< E₂] : Prop where
  map_surj : ∀ (i : E₁.I) (x : E₁.O i), ∃ y, (Subeffect.map (E₂ := E₂) i).2 y = x

instance {E₁ : Effect.{u}} : LawfulSubeffect E₁ E₁ := ⟨fun _ x => ⟨x, rfl⟩⟩

instance {E₁ E₂ E' : Effect.{u}} [E₁ -< E'] [E₂ -< E'] [h₁ : LawfulSubeffect E₁ E']
    [h₂ : LawfulSubeffect E₂ E'] : LawfulSubeffect (E₁ ⊕ₑ E₂) E' where
  map_surj
    | .inl i, x => h₁.map_surj i x
    | .inr i, x => h₂.map_surj i x

instance (priority := mid) {E₁ E₂ E' : Effect.{u}} [E₁ -< E₂] [h : LawfulSubeffect E₁ E₂] :
    LawfulSubeffect E₁ (E₂ ⊕ₑ E') where
  map_surj i x := h.map_surj i x

instance (priority := low) {E₁ E₂ E' : Effect.{u}} [E₁ -< E₂] [h : LawfulSubeffect E₁ E₂] :
    LawfulSubeffect E₁ (E' ⊕ₑ E₂) where
  map_surj i x := h.map_surj i x

/-- Atomic tree triggering a single event. -/
def CTree.trigger (e : E.I) : CTree.{u,0} E B (E.O e) := .vis e pure
/-- Atomic tree triggering a single event of a sub-interface. -/
def CTree.trigger' (E₁ : Effect.{u}) [E₁ -< E] (e : E₁.I) : CTree.{u,0} E B (E₁.O e) := .vis' e pure
/-- Atomic tree with a single branching. -/
def CTree.branch (c : B.I) : CTree.{u,0} E B (B.O c) := .br c pure
/-- Atomic tree with a single branching over a sub-interface. -/
def CTree.branch' (B₁ : Effect.{u}) [B₁ -< B] (c : B₁.I) : CTree.{u,0} E B (B₁.O c) := .br' c pure
@[simp] theorem vis'_bind {E₁ : Effect.{u}} [E₁ -< E] (e : E₁.I) (h : E₁.O e → CTree E B R)
    (k : R → CTree E B S) : CTree.vis' e h >>= k = .vis' e fun x => h x >>= k := rfl
@[simp] theorem br'_bind {B₁ : Effect.{u}} [B₁ -< B] (c : B₁.I) (h : B₁.O c → CTree E B R)
    (k : R → CTree E B S) : CTree.br' c h >>= k = .br' c fun x => h x >>= k := rfl
@[simp] theorem brS'_bind {B₁ : Effect.{u}} [B₁ -< B] (c : B₁.I) (h : B₁.O c → CTree E B R)
    (k : R → CTree E B S) : CTree.brS' c h >>= k = .brS' c fun x => h x >>= k := rfl

/-! ## Bounded branching -/

section Branching
variable (t u : CTree E B R)

def CTree.br2 [B2 -< B] : CTree E B R :=
  .br' (B₁ := B2) ⟨⟩ fun b : ULift Bool => if b.down then t else u
def CTree.brS2 [B2 -< B] : CTree E B R :=
  .brS' (B₁ := B2) ⟨⟩ fun b : ULift Bool => if b.down then t else u
/-- Finite branching over `n` branches. -/
def CTree.brn [Bn -< B] (n : Nat) (k : Fin n → CTree E B R) : CTree E B R :=
  .br' (B₁ := Bn) ⟨n⟩ fun x : ULift (Fin n) => k x.down
def CTree.brSn [Bn -< B] (n : Nat) (k : Fin n → CTree E B R) : CTree E B R :=
  .brS' (B₁ := Bn) ⟨n⟩ fun x : ULift (Fin n) => k x.down

end Branching

/-! ## Loops -/

/-- Silent divergence. -/
def CTree.spin : CTree E B R := .iter (PUnit.unit : PUnit.{max u v + 1}) fun _ => .ret (.inl PUnit.unit)
/-- Observable divergence, guarding the back edge after the step. -/
def CTree.spinS : CTree E B R := .iter (PUnit.unit : PUnit.{max u v + 1}) fun _ => .step (.ret (.inl PUnit.unit))
def CTree.spin_gen (c : B.I) : CTree E B R :=
  .iter (PUnit.unit : PUnit.{max u v + 1}) fun _ => .br c fun _ => .ret (.inl PUnit.unit)
def CTree.spinS_gen (c : B.I) : CTree E B R :=
  .iter (PUnit.unit : PUnit.{max u v + 1}) fun _ => .brS c fun _ => .ret (.inl PUnit.unit)

/-- Repeat a computation forever, guarding each iteration. -/
def CTree.forever (k : R → CTree E B R) (i : R) : CTree E B R :=
  .iter i fun j => Sum.inl <$> k j

/-- Take an observable step before each guarded back edge. -/
def CTree.iterS (s : I → CTree.{u,v} E B (I ⊕ R)) (i : I) : CTree E B R :=
  .iter i fun j => s j >>= fun
    | .inl j' => .step (.ret (.inl j'))
    | .inr r => .ret (.inr r)

/-- The same tree at a larger loop-state universe; return values are lifted. -/
def CTree.lift {X : Type (max u v)} : CTree.{u,v} E B X → CTree.{u,max v w} E B (ULift.{w} X)
  | .ret x => .ret (.up x)
  | .stuck => .stuck
  | .step t => .step (lift t)
  | .guard t => .guard (lift t)
  | .vis e k => .vis e fun x => lift (k x)
  | .br c k => .br c fun x => lift (k x)
  | .iter i s => .iter (ULift.up.{w} i) fun j =>
      (fun z => Sum.map ULift.up.{w} ULift.up.{w} z.down) <$> lift (s j.down)

section Lift
open CTree

@[simp] theorem lift_ret (x : R) : lift.{u,v,w} (.ret x : CTree E B R) = .ret (.up x) := rfl
@[simp] theorem lift_stuck : lift.{u,v,w} (.stuck : CTree E B R) = .stuck := rfl
@[simp] theorem lift_step (t : CTree E B R) : lift.{u,v,w} t.step = (lift t).step := rfl
@[simp] theorem lift_guard (t : CTree E B R) : lift.{u,v,w} t.guard = (lift t).guard := rfl
@[simp] theorem lift_vis (e : E.I) (k : E.O e → CTree E B R) :
    lift.{u,v,w} (.vis e k) = .vis e fun x => lift (k x) := rfl
@[simp] theorem lift_br (c : B.I) (k : B.O c → CTree E B R) :
    lift.{u,v,w} (.br c k) = .br c fun x => lift (k x) := rfl
@[simp] theorem lift_iter (i : I) (s : I → CTree.{u,v} E B (I ⊕ R)) :
    lift.{u,v,w} (.iter i s) = .iter (ULift.up.{w} i) fun j =>
      (fun z => Sum.map ULift.up.{w} ULift.up.{w} z.down) <$> lift (s j.down) := rfl

@[simp] theorem lift_map (f : R → S) (t : CTree E B R) :
    lift.{u,v,w} (f <$> t) = (fun x => ULift.up.{w} (f x.down)) <$> lift t := by
  induction t generalizing S <;> try rfl
  case step | guard | vis | br => simp only [map_step, map_guard, map_vis, map_br,
    lift_step, lift_guard, lift_vis, lift_br, *]
  case iter i s ih =>
    simp only [map_iter, lift_iter, ih, map_map]
    congr 1; funext j; congr 1; funext ⟨z⟩; cases z <;> rfl

@[simp] theorem lift_bind (t : CTree E B R) (k : R → CTree E B S) :
    lift.{u,v,w} (t >>= k) = lift t >>= fun x => lift (k x.down) := by
  induction t generalizing S <;> try rfl
  case step | guard | vis | br => simp only [step_bind, guard_bind, vis_bind, br_bind,
    lift_step, lift_guard, lift_vis, lift_br, *]
  case iter i s ih =>
    simp only [iter_bind, lift_iter, ih, map_bind, bind_map]
    congr 1; funext j; congr 1; funext ⟨z⟩; cases z with
    | inl => rfl
    | inr => simp only [Function.comp_apply, Sum.map_inr, bindK, map_eq, lift_map, map_map]; rfl

end Lift

@[simp] theorem observe_spin : (CTree.spin : CTree E B R).observe = .guard .spin := rfl
@[simp] theorem observe_spinS : (CTree.spinS : CTree E B R).observe = .step (.guard .spinS) := rfl
@[simp] theorem observe_spin_gen (c : B.I) :
    (CTree.spin_gen c : CTree E B R).observe = .br c fun _ => .guard (.spin_gen c) := rfl
@[simp] theorem observe_spinS_gen (c : B.I) :
    (CTree.spinS_gen c : CTree E B R).observe = .br c fun _ => .step (.guard (.spinS_gen c)) := rfl
@[simp] theorem spin_bind (k : R → CTree E B S) : CTree.spin >>= k = .spin := rfl
@[simp] theorem spinS_bind (k : R → CTree E B S) : CTree.spinS >>= k = .spinS := rfl
@[simp] theorem spin_gen_bind (c : B.I) (k : R → CTree E B S) :
    CTree.spin_gen c >>= k = .spin_gen c := rfl
@[simp] theorem spinS_gen_bind (c : B.I) (k : R → CTree E B S) :
    CTree.spinS_gen c >>= k = .spinS_gen c := rfl
@[simp] theorem map_spin (f : R → S) : f <$> (CTree.spin : CTree E B R) = .spin := rfl
@[simp] theorem map_spinS (f : R → S) : f <$> (CTree.spinS : CTree E B R) = .spinS := rfl

section
open CTree

theorem observe_map (f : R → S) (t : CTree E B R) :
    observe (f <$> t) = CTreeF.map f (f <$> ·) (observe t) := by
  induction t generalizing S <;> try rfl
  case iter X J i s ih =>
    let body := fun j => Sum.map (id : J → J) f <$> s j
    have turn (v : CTree E B (J ⊕ X)) :
        (Sum.map id f <$> v) >>= iterK body = f <$> (v >>= iterK s) := by
      rw [_root_.bind_map_left, _root_.map_bind]
      apply congrArg (v >>= ·)
      funext a
      cases a <;> rfl
    change observeIter body (observe (Sum.map id f <$> s i)) = _
    rw [ih i]
    change observeIter body _ = CTreeF.map f (f <$> ·) (observeIter s (observe (s i)))
    cases observe (s i) with
    | ret a => cases a <;> rfl
    | _ => simp only [CTreeF.map, observeIter, bind_eq, turn]

theorem observe_bind (t : CTree E B R) (k : R → CTree E B S) :
    observe (t >>= k) = CTreeF.bind (observe t) k := by
  induction t generalizing S <;> try rfl
  case iter X J i s ih =>
    let body := fun j => s j >>= bindK (I := J) k
    have exit (v : CTree E B S) : (Sum.inr <$> v) >>= iterK body = v := by
      rw [_root_.bind_map_left]
      exact _root_.bind_pure v
    have turn (v : CTree E B (J ⊕ X)) :
        (v >>= bindK k) >>= iterK body = (v >>= iterK s) >>= k := by
      rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
      apply congrArg (v >>= ·)
      funext a
      cases a with
      | inl j => rfl
      | inr x => exact exit (k x)
    change observeIter body (observe (s i >>= bindK k)) = _
    rw [ih i]
    change observeIter body _ = CTreeF.bind (observeIter s (observe (s i))) k
    cases observe (s i) with
    | ret a =>
      cases a with
      | inl j => rfl
      | inr x =>
        change observeIter body (observe (Sum.inr <$> k x)) = observe (k x)
        rw [observe_map]
        cases observe (k x) <;> simp only [CTreeF.map, observeIter, bind_eq, exit]
    | _ => simp only [CTreeF.bind, observeIter, bind_eq, turn]

theorem observe_iter (i : I) (s : I → CTree E B (I ⊕ R)) :
    observe (.iter i s) = observe (s i >>= iterK s) := by
  rw [observe_bind]
  change observeIter s (observe (s i)) = _
  cases observe (s i) with
  | ret a => cases a <;> rfl
  | _ => rfl

theorem observe_lift (t : CTree E B R) :
    (lift.{u,v,w} t).observe = CTreeF.map ULift.up.{w} lift t.observe := by
  induction t <;> try rfl
  case iter X J i s ih =>
    let splitSum (x : ULift.{w} (J ⊕ X)) := Sum.map ULift.up.{w} ULift.up.{w} x.down
    let body := fun j : ULift.{w} J => splitSum <$> lift.{u,v,w} (s j.down)
    have turn (a : CTree.{u,v} E B (J ⊕ X)) :
        (splitSum <$> lift a) >>= iterK body = lift (a >>= iterK s) := by
      rw [bind_map, lift_bind]
      congr 1; funext ⟨z⟩; cases z <;> rfl
    change observeIter body (observe (splitSum <$> lift (s i))) =
      CTreeF.map ULift.up lift (observeIter s (observe (s i)))
    rw [observe_map, ih i]
    cases observe (s i) with
    | ret z => cases z <;> rfl
    | _ => simp only [CTreeF.map, observeIter, bind_eq, turn]

theorem observe_forever (k : R → CTree E B R) (i : R) :
    observe (forever k i) = observe (k i >>= fun j => .guard (forever k j)) := by
  rw [forever, observe_iter, _root_.bind_map_left]
  rfl

theorem observe_iterS (s : I → CTree E B (I ⊕ R)) (i : I) :
    observe (iterS s i) = observe (s i >>= fun
      | .inl j => .step (.guard (iterS s j))
      | .inr r => .ret r) := by
  rw [iterS, observe_iter, LawfulMonad.bind_assoc]
  apply congrArg observe
  apply congrArg (s i >>= ·)
  funext a
  cases a <;> rfl

end

/-! ## Constructor mismatches -/

section Mismatch
variable {r r' : R} {t t' : CTree E B R} {e e' : E.I} {c c' : B.I}
  {ke : E.O e → CTree E B R} {ke' : E.O e' → CTree E B R}
  {kc : B.O c → CTree E B R} {kc' : B.O c' → CTree E B R}

@[simp] theorem pure_ne_stuck : (pure r : CTree E B R) ≠ .stuck := nofun
@[simp] theorem pure_ne_step : (pure r : CTree E B R) ≠ .step t' := nofun
@[simp] theorem pure_ne_guard : (pure r : CTree E B R) ≠ .guard t' := nofun
@[simp] theorem pure_ne_vis : (pure r : CTree E B R) ≠ .vis e' ke' := nofun
@[simp] theorem pure_ne_br : (pure r : CTree E B R) ≠ .br c' kc' := nofun
@[simp] theorem stuck_ne_pure : (.stuck : CTree E B R) ≠ pure r' := nofun
@[simp] theorem stuck_ne_step : (.stuck : CTree E B R) ≠ .step t' := nofun
@[simp] theorem stuck_ne_guard : (.stuck : CTree E B R) ≠ .guard t' := nofun
@[simp] theorem stuck_ne_vis : (.stuck : CTree E B R) ≠ .vis e' ke' := nofun
@[simp] theorem stuck_ne_br : (.stuck : CTree E B R) ≠ .br c' kc' := nofun
@[simp] theorem step_ne_pure : (.step t : CTree E B R) ≠ pure r' := nofun
@[simp] theorem step_ne_stuck : (.step t : CTree E B R) ≠ .stuck := nofun
@[simp] theorem step_ne_guard : (.step t : CTree E B R) ≠ .guard t' := nofun
@[simp] theorem step_ne_vis : (.step t : CTree E B R) ≠ .vis e' ke' := nofun
@[simp] theorem step_ne_br : (.step t : CTree E B R) ≠ .br c' kc' := nofun
@[simp] theorem guard_ne_pure : (.guard t : CTree E B R) ≠ pure r' := nofun
@[simp] theorem guard_ne_stuck : (.guard t : CTree E B R) ≠ .stuck := nofun
@[simp] theorem guard_ne_step : (.guard t : CTree E B R) ≠ .step t' := nofun
@[simp] theorem guard_ne_vis : (.guard t : CTree E B R) ≠ .vis e' ke' := nofun
@[simp] theorem guard_ne_br : (.guard t : CTree E B R) ≠ .br c' kc' := nofun
@[simp] theorem vis_ne_pure : (.vis e ke : CTree E B R) ≠ pure r' := nofun
@[simp] theorem vis_ne_stuck : (.vis e ke : CTree E B R) ≠ .stuck := nofun
@[simp] theorem vis_ne_step : (.vis e ke : CTree E B R) ≠ .step t' := nofun
@[simp] theorem vis_ne_guard : (.vis e ke : CTree E B R) ≠ .guard t' := nofun
@[simp] theorem vis_ne_br : (.vis e ke : CTree E B R) ≠ .br c' kc' := nofun
@[simp] theorem br_ne_pure : (.br c kc : CTree E B R) ≠ pure r' := nofun
@[simp] theorem br_ne_stuck : (.br c kc : CTree E B R) ≠ .stuck := nofun
@[simp] theorem br_ne_step : (.br c kc : CTree E B R) ≠ .step t' := nofun
@[simp] theorem br_ne_guard : (.br c kc : CTree E B R) ≠ .guard t' := nofun
@[simp] theorem br_ne_vis : (.br c kc : CTree E B R) ≠ .vis e' ke' := nofun

@[simp] theorem pure_eq_pure_iff : (pure r : CTree E B R) = pure r' ↔ r = r' := by
  simp [← ret_eq_pure]

theorem vis_eq_vis_iff' : (.vis e ke : CTree E B R) = .vis e' ke' ↔ e = e' ∧ HEq ke ke' := by
  simp only [CTree.vis.injEq]

theorem br_eq_br_iff' : (.br c kc : CTree E B R) = .br c' kc' ↔ c = c' ∧ HEq kc kc' := by
  simp only [CTree.br.injEq]

theorem spin_ne_pure : (CTree.spin : CTree E B R) ≠ pure r := nofun
theorem spin_ne_stuck : (CTree.spin : CTree E B R) ≠ .stuck := nofun
theorem spinS_ne_pure : (CTree.spinS : CTree E B R) ≠ pure r := nofun
theorem spinS_ne_stuck : (CTree.spinS : CTree E B R) ≠ .stuck := nofun

end Mismatch

/-! ## Equations of atomic trees -/

section Atomic
variable {Y : Type u}

@[simp] theorem bind_trigger (e : E.I) (k : E.O e → CTree E B Y) :
    CTree.trigger e >>= k = .vis e k := by
  simp [CTree.trigger]

@[simp] theorem bind_branch (c : B.I) (k : B.O c → CTree E B Y) :
    CTree.branch c >>= k = .br c k := by
  simp [CTree.branch]

@[simp] theorem bind_trigger' {E₁ : Effect.{u}} [E₁ -< E] (e : E₁.I) (k : E₁.O e → CTree E B Y) :
    CTree.trigger' E₁ e >>= k = .vis' e k := by
  simp [CTree.trigger']

@[simp] theorem bind_branch' {B₁ : Effect.{u}} [B₁ -< B] (c : B₁.I) (k : B₁.O c → CTree E B Y) :
    CTree.branch' B₁ c >>= k = .br' c k := by
  simp [CTree.branch']

end Atomic

section BindInv
variable {X Y : Type (max u v)}
variable {t : CTree E B X} {k : X → CTree E B Y}

theorem observe_bind_ret_inv {r : Y} (h : (t >>= k).observe = .ret r) :
    ∃ x, t.observe = .ret x ∧ (k x).observe = .ret r := by
  rw [observe_bind] at h
  generalize t.observe = o at *
  cases o with
  | ret x => exact ⟨x, rfl, h⟩
  | _ => cases h

theorem observe_bind_stuck_inv  (h : (t >>= k).observe = .stuck) :
    (∃ x, t.observe = .ret x ∧ (k x).observe = .stuck) ∨
      t.observe = .stuck := by
  rw [observe_bind] at h
  generalize t.observe = o at *
  cases o with
  | ret x => exact .inl ⟨x, rfl, h⟩
  | stuck => exact .inr rfl
  | _ => cases h

theorem observe_bind_guard_inv {u : CTree E B Y} (h : (t >>= k).observe = .guard u) :
    (∃ x, t.observe = .ret x ∧ (k x).observe = .guard u) ∨
      ∃ t', t.observe = .guard t' ∧ u = t' >>= k := by
  rw [observe_bind] at h
  generalize t.observe = o at *
  cases o with
  | ret x => exact .inl ⟨x, rfl, h⟩
  | guard t' => cases h; exact .inr ⟨_, rfl, rfl⟩
  | _ => cases h

theorem observe_bind_step_inv {u : CTree E B Y} (h : (t >>= k).observe = .step u) :
    (∃ x, t.observe = .ret x ∧ (k x).observe = .step u) ∨
      ∃ t', t.observe = .step t' ∧ u = t' >>= k := by
  rw [observe_bind] at h
  generalize t.observe = o at *
  cases o with
  | ret x => exact .inl ⟨x, rfl, h⟩
  | step t' => cases h; exact .inr ⟨_, rfl, rfl⟩
  | _ => cases h

theorem observe_bind_vis_inv {e : E.I} {g : E.O e → CTree E B Y} (h : (t >>= k).observe = .vis e g) :
    (∃ x, t.observe = .ret x ∧ (k x).observe = .vis e g) ∨
      ∃ k₀, t.observe = .vis e k₀ ∧ ∀ x, g x = k₀ x >>= k := by
  rw [observe_bind] at h
  generalize t.observe = o at *
  cases o with
  | ret x => exact .inl ⟨x, rfl, h⟩
  | vis _ k₀ => cases h; exact .inr ⟨_, rfl, fun _ => rfl⟩
  | _ => cases h

theorem observe_bind_br_inv {c : B.I} {g : B.O c → CTree E B Y} (h : (t >>= k).observe = .br c g) :
    (∃ x, t.observe = .ret x ∧ (k x).observe = .br c g) ∨
      ∃ k₀, t.observe = .br c k₀ ∧ ∀ x, g x = k₀ x >>= k := by
  rw [observe_bind] at h
  generalize t.observe = o at *
  cases o with
  | ret x => exact .inl ⟨x, rfl, h⟩
  | br _ k₀ => cases h; exact .inr ⟨_, rfl, fun _ => rfl⟩
  | _ => cases h

end BindInv

/-! ## Instances -/

instance {E₁ : Effect.{u}} [E₁ -< E] : MonadTrigger E₁ (CTree.{u,0} E B) := ⟨CTree.trigger' E₁⟩
instance {B₁ : Effect.{u}} [B₁ -< B] : MonadBr B₁ (CTree.{u,0} E B) := ⟨CTree.branch' B₁⟩
instance : MonadStuck (CTree.{u,v} E B) := ⟨.stuck⟩
instance : MonadStep (CTree.{u,v} E B) := ⟨.step (pure ⟨⟩)⟩

end CTree
