/- SPDX-License-Identifier: MIT -/
module

public import CTree.Interp.Fold
public import CTree.Misc.Pure

/-! State operations for tree interpreters. `StateT` returns `(value, state)`. -/

@[expose] public section
namespace CTree
open Event (Effect Handler Subeffect)

variable {E C : Effect.{u}} {S : Type u}

section StateMonadOperations
variable {M : Type u → Type v}

instance [Functor M] [MonadIter M] : MonadIter (StateT S M) where
  iter body init s := MonadIter.iter (fun (i, s) =>
    (fun (r, s') => Sum.map (·, s') (·, s') r) <$> body i s) (init, s)

variable [Monad M]

instance [MonadBr C M] : MonadBr C (StateT S M) := ⟨fun c s => do let x ← mbr c; pure (x, s)⟩
instance [MonadTrigger E M] : MonadTrigger E (StateT S M) :=
  ⟨fun e s => do let x ← mtrigger e; pure (x, s)⟩
instance [MonadStuck M] : MonadStuck (StateT S M) := ⟨fun _ => mstuck⟩
instance [MonadStep M] : MonadStep (StateT S M) := ⟨fun s => do let _ ← mstep; pure (⟨⟩, s)⟩

end StateMonadOperations

section StateE
variable (S : Type u)

/-- Operations of the state effect (Rocq `stateE`'s constructors `Get`, `Put`). -/
inductive StateOp
  | get
  | put (s : S)

/-- The state effect: `get` answers the state, `put s` answers `⟨⟩`. -/
def stateE : Effect.{u} := ⟨StateOp S, fun | .get => S | .put _ => PUnit⟩

variable {S}

/-- Read the state. -/
def get [stateE S -< E] : CTree.{u,0} E C S := CTree.trigger' (stateE S) StateOp.get

/-- Overwrite the state. -/
def put [stateE S -< E] (s : S) : CTree.{u,0} E C PUnit := CTree.trigger' (stateE S) (StateOp.put s)

/-- The standard handler of the state effect. -/
def h_state : Handler (stateE S) (StateT S (CTree.{u,0} E C))
  | .get => fun s => pure (s, s)
  | .put s' => fun _ => pure (⟨⟩, s')

/-- Re-emit an event, leaving the state unchanged. -/
def pure_state (e : E.I) : StateT S (CTree.{u,0} E C) (E.O e) := fun s =>
  CTree.trigger e >>= fun x => pure (x, s)

end StateE

end CTree
end

namespace CTree
open Event (Effect Handler Subeffect)

section Congruence
open FixedPoint
universe u v
variable {E F C D : Effect.{u}} [C -< D] [law : LawfulSubeffect C D]
  {X Y : Type (max u v)} {S : Type u} {A : E.I → Type (max u v)}

-- A stateless interpreter is the case in which the state is `PUnit`.
private def interpLayer (run : CTree.{u,v} E C X → S → CTree.{u,v} F D Y)
    (h : (e : E.I) → S → CTree.{u,v} F D (A e)) (dec : ∀ e, A e → E.O e × S)
    (enc : X → S → Y) (s : S) :
    CTreeF E C X (CTree E C X) → CTreeF F D Y (CTree F D Y)
  | .ret r => .ret (enc r s)
  | .stuck => .stuck
  | .step q => .step (.guard (run q s))
  | .guard q => .guard (run q s)
  | .vis e k => (h e s >>= fun a => .guard (run (k (dec e a).1) (dec e a).2)).head
  | .br c k => .br (Subeffect.map (E₂ := D) c).1 fun x =>
      .guard (run (k ((Subeffect.map (E₂ := D) c).2 x)) s)

variable {run : CTree.{u,v} E C X → S → CTree.{u,v} F D Y}
  {h : (e : E.I) → S → CTree.{u,v} F D (A e)} {dec : ∀ e, A e → E.O e × S}
  {enc : X → S → Y}
  (head_run : ∀ t s, (run t s).head = interpLayer run h dec enc s t.head)

private inductive Direct : Label.{u,v} E → CTreeF E C X (CTree E C X) → CTree E C X → Prop
  | ret (x : X) : Direct (.val x) (.ret x) .stuck
  | step (t : CTree E C X) : Direct .tau (.step t) t
  | obs (e : E.I) (k : E.O e → CTree E C X) (x : E.O e) : Direct (.obs e x) (.vis e k) (k x)

include head_run law

/-- Follow the silent prefix of a source transition in the interpreter. -/
private theorem interp_reach {l t r} (ht : trans (E := E) (B := C) (R := X) l t r) (s : S) :
    ∃ o, Direct l o r ∧ ∀ l' z, HeadStep l' (interpLayer run h dec enc s o) z →
      trans l' (run t s) z := by
  have go {l o r} (d : HeadStep (E := E) (B := C) (R := X) l o r) :
      ∃ p, Direct l p r ∧ ∀ l' z, HeadStep l' (interpLayer run h dec enc s p) z →
        HeadStep l' (interpLayer run h dec enc s o) z := by
    induction d using HeadStep.induct with
    | @br c x k _ _ _ ih =>
      obtain ⟨p, hp, lift⟩ := ih
      obtain ⟨y, hy⟩ := LawfulSubeffect.map_surj (E₂ := D) c x
      refine ⟨p, hp, fun l' z hz => trans.br y (.guard ?_)⟩
      rw [hy, trans_iff_headStep, head_run]
      exact lift l' z hz
    | guard _ ih =>
      obtain ⟨p, hp, lift⟩ := ih
      refine ⟨p, hp, fun l' z hz => trans.guard ?_⟩
      rw [trans_iff_headStep, head_run]
      exact lift l' z hz
    | step => exact ⟨_, .step _, fun _ _ hz => hz⟩
    | obs x => exact ⟨_, .obs _ _ x, fun _ _ hz => hz⟩
    | val => exact ⟨_, .ret _, fun _ _ hz => hz⟩
  obtain ⟨p, hp, lift⟩ := go (trans_iff_headStep.1 ht)
  exact ⟨p, hp, fun l' z hz => trans_iff_headStep.2 (head_run t s ▸ lift l' z hz)⟩

private theorem interp_val {x : X} {t r} (ht : trans (.val x) t r) (s : S) :
    trans (.val (enc x s)) (run t s) .stuck := by
  obtain ⟨_, hp, lift⟩ := interp_reach head_run ht s
  cases hp with | ret => exact lift _ _ .val

private theorem interp_tau {t r} (ht : trans .tau t r) (s : S) :
    trans .tau (run t s) (.guard (run r s)) := by
  obtain ⟨_, hp, lift⟩ := interp_reach head_run ht s
  cases hp with | step => exact lift _ _ .step

private theorem interp_obs {e : E.I} {x : E.O e} {t r} (ht : trans (.obs e x) t r) (s : S) :
    ∃ k : E.O e → CTree E C X, r = k x ∧ ∀ l' z,
      trans l' (h e s >>= fun a => .guard (run (k (dec e a).1) (dec e a).2)) z →
        trans l' (run t s) z := by
  obtain ⟨_, hp, lift⟩ := interp_reach head_run ht s
  cases hp with | obs _ k _ => exact ⟨k, rfl, fun _ _ hz => lift _ _ (trans_iff_headStep.1 hz)⟩

omit head_run law in
private theorem det_bind_guard {V : Type (max u v)} {q : CTree.{u,v} F D V} {a : V}
    (hq : epsilon_det_ret q a) (k : V → CTree.{u,v} F D Y) :
    q >>= (fun x => .guard (k x)) ~ k a := by
  have hr : q ~ (pure a : CTree F D V) := by
    induction hq with
    | ret he => exact sbisim_of_head he.head_eq
    | guard he _ ih => exact sbisim_trans (sbisim_of_head he.head_eq) (sbisim_trans (sb_guard _) ih)
  exact sbisim_trans (sbisim_clo_bind_eq (k₂ := fun x => .guard (k x)) hr
    (fun x => sbisim_refl _)) (sb_guard (k a))

/-- Match one output transition, descending in fuel whenever an input event is handled silently. -/
private theorem interp_match (hh : ∀ e s, is_simple (h e s))
    {R : Rel (CTree.{u,v} F D Y) (CTree F D Y)} (done : R .stuck .stuck)
    (next : ∀ (a b : CTree E C X) s z w, a ~ b → z ~ run a s → w ~ run b s → R z w)
    {t u s l z n} (sim : ss Eq (sbisim Eq) t u) (hz : transWithin n l (run t s) z) :
    ∃ w, trans l (run u s) w ∧ R z w := by
  induction n using Nat.strong_induction_on generalizing t u s l z with
  | ind n ih =>
    unfold transWithin at hz
    rw [head_run] at hz
    cases he : t.head <;> rw [he] at hz
    case ret x =>
      cases hz
      obtain ⟨_, b, hb, _, rfl⟩ := sim _ _ ((exposes_iff_head.2 he).trans_iff.2 .val)
      exact ⟨_, interp_val head_run hb s, done⟩
    case stuck => cases hz
    case step a =>
      cases hz
      obtain ⟨_, b, hb, hab, rfl⟩ := sim _ _ ((exposes_iff_head.2 he).trans_iff.2 .step)
      exact ⟨_, interp_tau head_run hb s, next a b s _ _ hab (sb_guard _) (sb_guard _)⟩
    case guard a =>
      cases hz with
      | guard ha =>
        refine ih _ (Nat.lt_succ_self _) (t := a) (u := u) ?_ ha
        exact fun l' r hr => sim l' r ((exposes_iff_head.2 he).trans_iff.2 (trans.guard hr))
    case br c k =>
      cases hz with
      | br y hy =>
        cases hy with
        | guard ha =>
          refine ih _ (by omega) (t := k ((Subeffect.map (E₂ := D) c).2 y)) (u := u) ?_ ha
          exact fun l' r hr => sim l' r ((exposes_iff_head.2 he).trans_iff.2 (trans.br _ hr))
    case vis e k =>
      let cont (k : E.O e → CTree E C X) (a : A e) := run (k (dec e a).1) (dec e a).2
      change transWithin n l (h e s >>= fun a => .guard (cont k a)) z at hz
      have matchObs (a : A e) := sim (.obs e (dec e a).1) _
        ((exposes_iff_head.2 he).trans_iff.2 (HeadStep.obs (dec e a).1))
      rcases transWithin_bind_guard_inv hz with ⟨hl, q, hq, rfl⟩ | ⟨a, m, hm, ha, hz⟩
      · rcases hh e s with hv | hr
        · exact False.elim (hl (hv _ _ hq))
        obtain ⟨a, hret⟩ := hr _ _ hq
        obtain ⟨_, b, hb, hab, rfl⟩ := matchObs a
        obtain ⟨k', rfl, lift⟩ := interp_obs head_run hb s
        exact ⟨_, lift _ _ (trans_bind_l hl hq), next _ _ (dec e a).2 _ _ hab
          (det_bind_guard hret (cont k)) (det_bind_guard hret (cont k'))⟩
      · obtain ⟨_, b, hb, hab, rfl⟩ := matchObs a
        obtain ⟨k', rfl, lift⟩ := interp_obs head_run hb s
        obtain ⟨w, hw, hr⟩ := ih m hm (sbisim_unfold.1 hab).1 hz
        exact ⟨w, lift _ _ (trans_bind_r ha (.guard hw)), hr⟩

private theorem interp_congr (hh : ∀ e s, is_simple (h e s)) :
    ∀ t u, t ~ u → ∀ s, run t s ~ run u s := by
  coinduction R hR ih
  intro t u htu s
  have forward {a b : CTree E C X} (hab : a ~ b) {l z} (hz : trans l (run a s) z) :
      ∃ w, trans l (run b s) w ∧ R z w := by
    obtain ⟨n, hz⟩ := trans_iff_exists_within.1 hz
    exact interp_match head_run hh (sb_chain_refl (fun _ => rfl) hR _)
      (fun a b s z w hab hz hw => sbisim_clos_sb hR z _ _ w hz (ih a b hab s) (sbisim_symm hw))
      (sbisim_unfold.1 hab).1 hz
  constructor
  · intro l z hz
    obtain ⟨w, hw, hzw⟩ := forward htu hz
    exact ⟨l, w, hw, hzw, rfl⟩
  · intro l w hw
    obtain ⟨z, hz, hwz⟩ := forward (sbisim_symm htu) hw
    exact ⟨l, z, hz, sb_chain_symm (fun _ _ h => h.symm) hR _ _ hwz, rfl⟩

omit head_run

public theorem interpWith_sbisim_eq {h : (e : E.I) → CTree.{u,v} F D (A e)}
    {dec : ∀ e, A e → E.O e} (hh : ∀ e, is_simple (h e)) {t u : CTree.{u,v} E C X}
    (htu : t ~ u) : interpWith h dec t ~ interpWith h dec u :=
  interp_congr (run := fun t (_ : PUnit.{u+1}) => interpWith h dec t)
    (h := fun e _ => h e) (dec := fun e a => (dec e a, ⟨⟩)) (enc := fun x _ => x)
    (fun t _ => head_interpWith h dec t) (fun e _ => hh e) t u htu ⟨⟩

public theorem interpStateWith_sbisim_eq {h : (e : E.I) → S → CTree.{u,v} F D (A e)}
    {dec : ∀ e, A e → E.O e × S} (hh : ∀ e s, is_simple (h e s)) {t u : CTree.{u,v} E C X}
    (htu : t ~ u) (s : S) : interpStateWith h dec t s ~ interpStateWith h dec u s :=
  interp_congr (enc := Prod.mk) (head_interpStateWith h dec) hh t u htu s

public theorem interp_sbisim_eq {h : Handler E (CTree.{u,0} F D)} (hh : ∀ e, is_simple (h e))
    {X : Type u} {t u : CTree.{u,0} E C X} (htu : t ~ u) : interp h t ~ interp h u :=
  interpWith_sbisim_eq hh htu

public theorem interp_state_sbisim_eq {h : Handler E (StateT S (CTree.{u,0} F D))}
    (hh : ∀ e s, is_simple (h e s)) {X : Type u} {t u : CTree.{u,0} E C X}
    (htu : t ~ u) (s : S) : interp_state h t s ~ interp_state h u s :=
  interpStateWith_sbisim_eq hh htu s

public theorem interpL_sbisim_eq {h : Handler E (CTree.{u,0} F D)} (hh : ∀ e, is_simple (h e))
    {t u : CTree.{u,v} E C X} (htu : t ~ u) : interpL h t ~ interpL h u :=
  interpWith_sbisim_eq (fun e => is_simple_lift (hh e)) htu

public theorem interp_stateL_sbisim_eq {h : Handler E (StateT S (CTree.{u,0} F D))}
    (hh : ∀ e s, is_simple (h e s)) {t u : CTree.{u,v} E C X}
    (htu : t ~ u) (s : S) : interp_stateL h t s ~ interp_stateL h u s :=
  interpStateWith_sbisim_eq (h := fun e s => CTree.lift.{u,0,v} (h e s))
    (dec := fun _ => ULift.down) (fun e s => is_simple_lift (hh e s)) htu s

end Congruence
end CTree
