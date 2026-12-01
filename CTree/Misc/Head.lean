/- SPDX-License-Identifier: MIT -/
module

public import CTree.Eq.Trans

/-! Actions of a tree, with residuals named by paths from its root (← Misc/Head.v). -/

@[expose] public section
universe u v
namespace CTree
open Event (Effect Subeffect)
variable {E B : Effect.{u}} {R : Type (max u v)}

inductive Dir (E B : Effect.{u}) : Type (max u v)
  | next
  | obs (e : E.I) (x : E.O e)
  | br (c : B.I) (x : B.O c)

abbrev Path (E B : Effect.{u}) : Type (max u v) := List (Dir.{u,v} E B)

def CTreeF.child [DecidableEq E.I] [DecidableEq B.I] :
    CTreeF E B R (CTree.{u,v} E B R) → Dir.{u,v} E B → CTree.{u,v} E B R
  | .step t, .next | .guard t, .next => t
  | .vis e k, .obs e' x => if h : e' = e then k (h ▸ x) else .stuck
  | .br c k, .br c' x => if h : c' = c then k (h ▸ x) else .stuck
  | _, _ => .stuck

variable [DecidableEq E.I] [DecidableEq B.I]

/-- Replay the path, returning `stuck` if it leaves the tree. -/
def CTree.after (t : CTree.{u,v} E B R) : Path.{u,v} E B → CTree.{u,v} E B R
  | [] => t
  | d :: p => (t.head.child d).after p

theorem after_append (t : CTree.{u,v} E B R) (p q : Path.{u,v} E B) :
    t.after (p ++ q) = (t.after p).after q := by
  induction p generalizing t with
  | nil => rfl
  | cons d p ih => exact ih _

inductive HAction (E B : Effect.{u}) (R : Type (max u v)) : Type (max u v)
  | ret (r : R)
  | step (p : Path.{u,v} E B)
  | vis (e : E.I) (k : E.O e → Path.{u,v} E B)

variable {F C : Effect.{u}} [B -< C]

def CTree.actionsAt (t : CTree.{u,v} E B R) (p : Path.{u,v} E B) :
    CTree.{u,v} F C (HAction E B R) :=
  .iter p fun q ↦ match (t.after q).head with
    | .ret r => pure (.inr (.ret r))
    | .stuck => .stuck
    | .step _ => pure (.inr (.step (q ++ [.next])))
    | .guard _ => pure (.inl (q ++ [.next]))
    | .vis e _ => pure (.inr (.vis e fun x ↦ q ++ [.obs e x]))
    | .br c _ => .br' c fun x ↦ pure (.inl (q ++ [.br c x]))

private def actionLayer (t : CTree.{u,v} E B R) (p : Path.{u,v} E B) :
    CTreeF E B R (CTree E B R) →
      CTreeF F C (HAction E B R) (CTree.{u,v} F C (HAction E B R))
  | .ret r => .ret (.ret r)
  | .stuck => .stuck
  | .step _ => .ret (.step (p ++ [.next]))
  | .guard _ => .guard (t.actionsAt (p ++ [.next]))
  | .vis e _ => .ret (.vis e fun x ↦ p ++ [.obs e x])
  | .br c _ => .br (Subeffect.map (E₂ := C) c).1 fun y ↦
      .guard (t.actionsAt (p ++ [.br c ((Subeffect.map (E₂ := C) c).2 y)]))

private theorem head_actionsAt (t : CTree.{u,v} E B R) (p : Path.{u,v} E B) :
    (t.actionsAt p).head = actionLayer (F := F) (C := C) t p (t.after p).head := by
  rw [CTree.actionsAt, head_iter]
  cases he : (t.after p).head <;> rfl

private theorem after_child (t : CTree.{u,v} E B R) (p : Path E B) (d : Dir E B) :
    t.after (p ++ [d]) = (t.after p).head.child d := after_append t p [d]

private inductive Explains (t : CTree.{u,v} E B R) : HAction.{u,v} E B R →
    Label.{u,v} E → CTree.{u,v} E B R → Prop
  | ret (r : R) : Explains t (.ret r) (.val r) .stuck
  | step (p : Path E B) : Explains t (.step p) .tau (t.after p)
  | vis (e : E.I) (k : E.O e → Path E B) (x : E.O e) : Explains t (.vis e k) (.obs e x)
      (t.after (k x))

variable {t : CTree.{u,v} E B R} {p : Path.{u,v} E B}
local notation "actions" => CTree.actionsAt (F := F) (C := C) t

private theorem report_action [LawfulSubeffect B C] {l r} (ht : trans l (t.after p) r) :
    ∃ a : HAction.{u,v} E B R, trans (.val a) (actions p) .stuck ∧ Explains t a l r := by
  have go {l : Label.{u,v} E} {o : CTreeF E B R (CTree.{u,v} E B R)} {r} (h : HeadStep l o r) :
      ∀ p : Path.{u,v} E B, (t.after p).head = o →
      ∃ a, trans (.val a) (actions p) .stuck ∧ Explains t a l r := by
    induction h using HeadStep.induct with
    | @br c x k l r _ ih =>
      intro p ho
      have he : t.after (p ++ [.br c x]) = k x := by simp [after_child, ho, CTreeF.child]
      obtain ⟨a, ha, hr⟩ := ih _ (congrArg CTree.head he)
      obtain ⟨y, hy⟩ := LawfulSubeffect.map_surj (E₂ := C) c x
      refine ⟨a, trans_iff_headStep.2 ?_, hr⟩
      rw [head_actionsAt, ho]
      exact trans.br y (.guard (by simpa only [hy] using ha))
    | @guard v r l _ ih =>
      intro p ho
      have he : t.after (p ++ [.next]) = v := by rw [after_child, ho]; rfl
      obtain ⟨a, ha, hr⟩ := ih _ (congrArg CTree.head he)
      refine ⟨a, trans_iff_headStep.2 ?_, hr⟩
      rw [head_actionsAt, ho]; exact trans.guard ha
    | @step v =>
      intro p ho
      refine ⟨.step (p ++ [.next]), trans_iff_headStep.2 ?_, ?_⟩
      · rw [head_actionsAt, ho]; exact .val
      · have he : t.after (p ++ [.next]) = v := by rw [after_child, ho]; rfl
        exact he ▸ Explains.step (t := t) (p ++ [.next])
    | @obs e k x =>
      intro p ho
      refine ⟨.vis e (fun x ↦ p ++ [.obs e x]), trans_iff_headStep.2 ?_, ?_⟩
      · rw [head_actionsAt, ho]; exact .val
      · have he : t.after (p ++ [.obs e x]) = k x := by rw [after_child, ho]; simp [CTreeF.child]
        exact he ▸ Explains.vis (t := t) e (fun x ↦ p ++ [.obs e x]) x
    | val =>
      intro p ho
      exact ⟨_, trans_iff_headStep.2 (by rw [head_actionsAt, ho]; exact .val), .ret _⟩
  exact go (trans_iff_headStep.1 ht) p rfl

theorem trans_head_obs [LawfulSubeffect B C] {e : E.I} {x : E.O e} {u}
    (h : trans (.obs e x) (t.after p) u) :
    ∃ k : E.O e → Path.{u,v} E B, trans (.val (HAction.vis (R := R) e k)) (actions p) .stuck ∧
      u = t.after (k x) := by
  obtain ⟨_, ha, hr⟩ := report_action (F := F) (C := C) h
  cases hr; exact ⟨_, ha, rfl⟩

theorem trans_head_tau [LawfulSubeffect B C] {u} (h : trans .tau (t.after p) u) :
    ∃ q, trans (.val (HAction.step (E := E) (B := B) (R := R) q)) (actions p) .stuck ∧
      u = t.after q := by
  obtain ⟨_, ha, hr⟩ := report_action (F := F) (C := C) h
  cases hr; exact ⟨_, ha, rfl⟩

theorem trans_head_ret [LawfulSubeffect B C] {r : R} {u} (h : trans (.val r) (t.after p) u) :
    trans (.val (HAction.ret.{u,v} (E := E) (B := B) r)) (actions p) .stuck := by
  obtain ⟨_, ha, hr⟩ := report_action (F := F) (C := C) h
  cases hr; exact ha

/-- An action reported by the loop can be played from the starting residual. -/
private theorem action_sound {l z} (ht : trans l (actions p) z) :
    ∃ a : HAction.{u,v} E B R, l = .val a ∧ ∀ l' r, Explains t a l' r → trans l' (t.after p) r := by
  have go {l o z} (d : HeadStep l o z) : ∀ p : Path.{u,v} E B,
      (o = (actions p).head ∨ o = .guard (actions p)) →
      ∃ a : HAction.{u,v} E B R, l = .val a ∧ ∀ l' r, Explains t a l' r → trans l' (t.after p) r := by
    induction d using HeadStep.induct with
    | br y _ ih =>
      rintro p (ho | ho) <;> try cases ho
      rw [head_actionsAt] at ho
      cases he : (t.after p).head <;> rw [he] at ho <;> cases ho
      rename_i c k hd
      let x := (Subeffect.map (E₁ := B) (E₂ := C) c).2 y
      obtain ⟨a, hl, hr⟩ := ih (p ++ [.br c x]) (.inr rfl)
      refine ⟨a, hl, fun l r h ↦ (exposes_iff_head.2 he).trans_iff.2 (trans.br x ?_)⟩
      simpa [after_child, he, CTreeF.child] using hr l r h
    | guard _ ih =>
      rintro p (ho | ho)
      · rw [head_actionsAt] at ho
        cases he : (t.after p).head <;> rw [he] at ho <;> cases ho
        obtain ⟨a, hl, hr⟩ := ih (p ++ [.next]) (.inl rfl)
        refine ⟨a, hl, fun l r h ↦ (exposes_iff_head.2 he).trans_iff.2 (trans.guard ?_)⟩
        simpa only [after_child, he, CTreeF.child] using hr l r h
      · cases ho
        exact ih p (.inl rfl)
    | step | obs =>
      rintro p (ho | ho) <;> try cases ho
      rw [head_actionsAt] at ho
      cases he : (t.after p).head <;> rw [he] at ho <;> cases ho
    | val =>
      rintro p (ho | ho) <;> try cases ho
      rw [head_actionsAt] at ho
      cases he : (t.after p).head <;> rw [he] at ho <;> cases ho
      all_goals refine ⟨_, rfl, fun l r h ↦ ?_⟩; cases h
      · exact (exposes_iff_head.2 he).trans_iff.2 .val
      · rw [after_child, he]; exact (exposes_iff_head.2 he).trans_iff.2 .step
      · rw [after_child, he]; simp only [CTreeF.child]
        exact (exposes_iff_head.2 he).trans_iff.2 (.obs _)
  exact go (trans_iff_headStep.1 ht) p (.inl rfl)

theorem trans_head_inv {l u} (h : trans l (actions p) u) : IsVal l := by
  obtain ⟨a, rfl, _⟩ := action_sound h
  exact .val a

theorem trans_ARet {r : R} {u} (h : trans (.val (HAction.ret.{u,v} (E := E) (B := B) r))
    (actions p) u) : trans (.val r) (t.after p) .stuck := by
  obtain ⟨a, he, hr⟩ := action_sound h
  cases val_eq_inv he
  exact hr _ _ (.ret r)

theorem trans_ABr {q : Path.{u,v} E B} {u} (h : trans (.val (HAction.step (R := R) q))
    (actions p) u) : trans .tau (t.after p) (t.after q) := by
  obtain ⟨a, he, hr⟩ := action_sound h
  cases val_eq_inv he
  exact hr _ _ (.step q)

theorem trans_AVis {e : E.I} {k : E.O e → Path.{u,v} E B} {u}
    (h : trans (.val (HAction.vis (R := R) e k)) (actions p) u) (x : E.O e) :
    trans (.obs e x) (t.after p) (t.after (k x)) := by
  obtain ⟨a, he, hr⟩ := action_sound h
  cases val_eq_inv he
  exact hr _ _ (.vis e k x)

end CTree
