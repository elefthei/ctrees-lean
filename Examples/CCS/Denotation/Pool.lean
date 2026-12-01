/- SPDX-License-Identifier: MIT -/
module

public import Examples.CCS.Syntax
public import CTree.Misc.Head

/-! Parallel composition and replication on path-coded residuals (← CCS/Denotation.v). -/

@[expose] public section
namespace Examples.CCS
open Event CTree FixedPoint

@[implicit_reducible] def ActionE : Effect.{0} := ⟨action, fun _ ↦ Unit⟩
abbrev ccsC : Effect.{0} := B2
abbrev ccs := CTree.{0,0} ActionE ccsC PEmpty
abbrev ccsPath := Path.{0,0} ActionE ccsC
instance : DecidableEq ActionE.I := inferInstanceAs (DecidableEq action)
instance : DecidableEq ccsC.I := inferInstanceAs (DecidableEq PUnit)

def comm (a : action) : Label.{0,0} ActionE := .obs a ()
def nil : ccs := .stuck
def «prefix» (a : action) (P : ccs) : ccs := .vis a fun _ ↦ P
def plus (P Q : ccs) : ccs := .br2 P Q
def h_new (c : chan) : Handler ActionE (CTree.{0,0} ActionE ccsC) := fun a ↦
  match a with
  | .Send c' | .Rcv c' => if c = c' then .stuck else CTree.trigger a
def new (c : chan) (P : ccs) : ccs := interp (h_new c) P

/-- A parallel composition of residuals of the processes `base i`. -/
inductive Pool (ι : Type)
  | leaf (i : ι) (p : ccsPath)
  | par (a b : Pool ι)

inductive PAct (ι : Type)
  | step (s : Pool ι)
  | act (a : action) (s : Pool ι)

def Pool.actions {ι : Type} (base : ι → ccs) : Pool ι → CTree.{0,0} ActionE ccsC (PAct ι)
  | .leaf i p => (base i).actionsAt p >>= fun
      | .ret r => nomatch r
      | .step p' => pure (.step (.leaf i p'))
      | .vis a k => pure (.act a (.leaf i (k ())))
  | .par a b => CTree.br2
      (a.actions base >>= fun
        | .step a' => pure (.step (.par a' b))
        | .act x a' => CTree.br2 (pure (.act x (.par a' b)))
            (b.actions base >>= fun
              | .act y b' => if are_opposite x y then pure (.step (.par a' b')) else .stuck
              | .step _ => .stuck))
      (b.actions base >>= fun
        | .step b' => pure (.step (.par a b'))
        | .act y b' => pure (.act y (.par a b')))

def Pool.run {ι : Type} (base : ι → ccs) (s : Pool ι) : ccs :=
  .iter s fun s ↦ s.actions base >>= fun
    | .step s' => .step (pure (.inl s'))
    | .act a s' => .vis a fun _ ↦ pure (.inl s')

def para (P Q : ccs) : ccs :=
  Pool.run (fun b : Bool ↦ if b then P else Q) (.par (.leaf true []) (.leaf false []))

namespace CCSNotationsSem
scoped infixl:65 " ∥ " => para
end CCSNotationsSem

/-- `parabang P Q`, with the current left component named by the pool `s`. -/
def parabangAt (P Q : ccs) (s : Pool Bool) : ccs :=
  let base := fun b : Bool ↦ if b then P else Q
  let fresh : Pool Bool := .leaf false []
  .iter s fun s ↦ CTree.br2
    (s.actions base >>= fun
      | .step s' => .step (pure (.inl s'))
      | .act a s' => CTree.br2 (.vis a fun _ ↦ pure (.inl s'))
          (fresh.actions base >>= fun
            | .act b q' => if are_opposite a b then .step (pure (.inl (.par s' q'))) else .stuck
            | .step _ => .stuck))
    (fresh.actions base >>= fun
      | .step q' => .step (pure (.inl (.par s q')))
      | .act a q' => CTree.br2 (.vis a fun _ ↦ pure (.inl (.par s q')))
          (fresh.actions base >>= fun
            | .act b q'' =>
              if are_opposite a b then .step (pure (.inl (.par s (.par q' q'')))) else .stuck
            | .step _ => .stuck))

def parabang (P Q : ccs) : ccs := parabangAt P Q (.leaf true [])
def bang (P : ccs) : ccs := parabang P P

private abbrev OnlyReturns {X : Type} (t : CTree.{0,0} ActionE ccsC X) :=
  ∀ ⦃l u⦄, trans l t u → IsVal l

private theorem trans_read {X Y : Type} {t : CTree.{0,0} ActionE ccsC X}
    {k : X → CTree.{0,0} ActionE ccsC Y} (ht : OnlyReturns t) {l r} :
    trans l (t >>= k) r ↔ ∃ x, trans (.val x) t .stuck ∧ trans l (k x) r := by
  constructor
  · intro h
    rcases trans_bind_inv h with ⟨hl, _, h, _⟩ | h
    · exact (hl (ht h)).elim
    · exact h
  · rintro ⟨x, hx, hr⟩
    exact trans_bind_r hx hr

private theorem onlyReturns_bind {X Y : Type} {t : CTree.{0,0} ActionE ccsC X}
    {k : X → CTree.{0,0} ActionE ccsC Y} (ht : OnlyReturns t) (hk : ∀ x, OnlyReturns (k x)) :
    OnlyReturns (t >>= k) := by
  intro l r h
  obtain ⟨x, _, hr⟩ := (trans_read ht).1 h
  exact hk x hr

private theorem onlyReturns_pure {X : Type} (x : X) : OnlyReturns (pure x) := by
  intro l r h
  obtain ⟨_, rfl⟩ := trans_ret_inv h
  exact .val _

private theorem onlyReturns_br2 {X : Type} {s t : CTree.{0,0} ActionE ccsC X}
    (hs : OnlyReturns s) (ht : OnlyReturns t) : OnlyReturns (CTree.br2 s t) := by
  intro l r h
  exact (trans_br2_inv h).elim (fun h ↦ hs h) (fun h ↦ ht h)

variable {ι κ : Type} {base : ι → ccs} {base' : κ → ccs}

theorem trans_actions_inv {s : Pool ι} :
    ∀ ⦃l u⦄, trans l (s.actions base) u → IsVal l := by
  induction s with
  | leaf i p =>
    apply onlyReturns_bind (fun {_ _} h ↦ trans_head_inv h)
    intro act
    cases act with
    | ret x => exact nomatch x
    | step q => exact onlyReturns_pure _
    | vis e k => exact onlyReturns_pure _
  | par s t hs ht =>
    apply onlyReturns_br2
    · apply onlyReturns_bind hs
      intro act
      rcases act with s' | ⟨a, s'⟩
      · exact onlyReturns_pure _
      · apply onlyReturns_br2 (onlyReturns_pure _)
        apply onlyReturns_bind ht
        intro act
        rcases act with t' | ⟨b, t'⟩
        · exact fun {_ _} h ↦ (trans_stuck_inv h).elim
        · dsimp only
          split
          · exact onlyReturns_pure _
          · exact fun {_ _} h ↦ (trans_stuck_inv h).elim
    · apply onlyReturns_bind ht
      intro act
      cases act <;> exact onlyReturns_pure _

/-- The guarded execution loop decodes one of these moves per iteration. -/
def Pool.Move (base : ι → ccs) (s : Pool ι) (l : Label.{0,0} ActionE) (s' : Pool ι) : Prop :=
  match l with
  | .tau => trans (.val (PAct.step s')) (s.actions base) .stuck
  | .obs a _ => trans (.val (PAct.act a s')) (s.actions base) .stuck
  | .val _ => False

private theorem read_actions {X : Type} {s : Pool ι} {k : PAct ι → CTree.{0,0} ActionE ccsC X}
    {l r} : trans l (s.actions base >>= k) r ↔
    (∃ s', Pool.Move base s .tau s' ∧ trans l (k (.step s')) r) ∨
    (∃ a s', Pool.Move base s (comm a) s' ∧ trans l (k (.act a s')) r) := by
  rw [trans_read trans_actions_inv]
  constructor
  · rintro ⟨s' | ⟨a, s'⟩, h, hr⟩
    · exact .inl ⟨_, h, hr⟩
    · exact .inr ⟨_, _, h, hr⟩
  · rintro (⟨s', h, hr⟩ | ⟨a, s', h, hr⟩)
    · exact ⟨.step s', h, hr⟩
    · exact ⟨.act a s', h, hr⟩

private theorem returned {X : Type} {x y : X} :
    trans (.val x) (pure y : CTree.{0,0} ActionE ccsC _) .stuck ↔ x = y :=
  ⟨fun h ↦ val_eq_inv (trans_ret_inv h).2, fun h ↦ h ▸ trans_ret _⟩

private theorem disabled {X : Type} {l : Label.{0,0} ActionE} {r : CTree.{0,0} ActionE ccsC X} :
    ¬ trans l .stuck r := trans_stuck_inv

private theorem trans_when {X : Type} {l : Label.{0,0} ActionE} {r t : CTree.{0,0} ActionE ccsC X}
    {b : Bool} : trans l (if b then t else .stuck) r ↔ b ∧ trans l t r := by
  cases b <;> simp [disabled]

theorem move_par_iff {s t r : Pool ι} {l : Label.{0,0} ActionE} :
    Pool.Move base (.par s t) l r ↔
    (∃ s', Pool.Move base s l s' ∧ r = .par s' t) ∨
    (∃ t', Pool.Move base t l t' ∧ r = .par s t') ∨
    (∃ s' t' a b, Pool.Move base s (comm a) s' ∧ Pool.Move base t (comm b) t' ∧
      are_opposite a b ∧ l = .tau ∧ r = .par s' t') := by
  cases l with
  | val x => simp [Pool.Move]
  | tau =>
    change trans (.val (PAct.step r)) _ .stuck ↔ _
    rw [Pool.actions]
    simp only [trans_br2_iff, read_actions, returned, trans_when, disabled, PAct.step.injEq,
      reduceCtorEq, and_false, exists_false, false_or, or_false,
      true_and]
    grind
  | obs a x =>
    cases x
    change trans (.val (PAct.act a r)) _ .stuck ↔ _
    rw [Pool.actions]
    simp only [trans_br2_iff, read_actions, returned, trans_when, disabled, PAct.act.injEq,
      reduceCtorEq, and_false, exists_false, false_or, or_false]
    change _ ↔ (∃ s', Pool.Move base s (comm a) s' ∧ _) ∨
      (∃ t', Pool.Move base t (comm a) t' ∧ _) ∨ _
    grind

theorem move_leaf_inv {i : ι} {p : ccsPath} {s' : Pool ι} {l : Label.{0,0} ActionE}
    (h : Pool.Move base (.leaf i p) l s') :
    ∃ q, s' = .leaf i q ∧ trans l ((base i).after p) ((base i).after q) := by
  cases l with
  | val x => exact False.elim h
  | tau =>
    change trans (.val (PAct.step s')) (_ >>= _) .stuck at h
    obtain ⟨x, hx, hr⟩ := (trans_read (fun {_ _} h ↦ trans_head_inv h)).1 h
    rcases x with v | q | ⟨e, k⟩
    · exact nomatch v
    · have he := returned.1 hr
      cases he
      exact ⟨q, rfl, trans_ABr hx⟩
    · cases returned.1 hr
  | obs a x =>
    cases x
    change trans (.val (PAct.act a s')) (_ >>= _) .stuck at h
    obtain ⟨x, hx, hr⟩ := (trans_read (fun {_ _} h ↦ trans_head_inv h)).1 h
    rcases x with v | q | ⟨e, k⟩
    · exact nomatch v
    · cases returned.1 hr
    · cases returned.1 hr
      exact ⟨_, rfl, trans_AVis hx ()⟩

theorem move_leaf {i : ι} {p : ccsPath} {l : Label.{0,0} ActionE} {r}
    (h : trans l ((base i).after p) r) :
    ∃ q, Pool.Move base (.leaf i p) l (.leaf i q) ∧ r = (base i).after q := by
  cases l with
  | val x => exact nomatch (trans_val_invT h).symm ▸ x
  | tau =>
    obtain ⟨q, hq, hr⟩ := trans_head_tau (F := ActionE) (C := ccsC) h
    exact ⟨q, trans_bind_r hq (trans_ret _), hr⟩
  | obs a x =>
    cases x
    obtain ⟨k, hk, hr⟩ := trans_head_obs (F := ActionE) (C := ccsC) h
    exact ⟨k (), trans_bind_r hk (trans_ret _), hr⟩

private theorem takes_step {X : Type} {t r : CTree.{0,0} ActionE ccsC X} {l} :
    trans l (.step t) r ↔ l = .tau ∧ r = t :=
  ⟨fun h ↦ (trans_step_inv h).symm, by rintro ⟨rfl, rfl⟩; exact .step⟩

private theorem takes_action {X : Type} {a : action} {k : ActionE.O a → CTree.{0,0} ActionE ccsC X}
    {l r} : trans l (.vis a k) r ↔ l = comm a ∧ r = k () := by
  constructor
  · intro h
    obtain ⟨⟨⟩, rfl, rfl⟩ := trans_vis_inv h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact trans_vis (E := ActionE) () k

theorem trans_run_iff {s : Pool ι} {l : Label.{0,0} ActionE} {r} :
    trans l (Pool.run base s) r ↔ ∃ s', Pool.Move base s l s' ∧ r = .guard (Pool.run base s') := by
  rw [Pool.run]
  rw [trans_iter, bind_assoc, read_actions]
  change ((∃ s', Pool.Move base s .tau s' ∧ trans l (.step (.guard (Pool.run base s'))) r) ∨
    (∃ a s', Pool.Move base s (comm a) s' ∧
      trans l (.vis a fun _ ↦ .guard (Pool.run base s')) r)) ↔ _
  simp only [takes_step, takes_action]
  cases l with
  | val x => simp [Pool.Move, comm]
  | tau => simp [comm]
  | obs a x =>
    cases x
    change _ ↔ ∃ s', Pool.Move base s (comm a) s' ∧ _
    simp [comm]

theorem trans_run_inv {s : Pool ι} {l : Label.{0,0} ActionE} {r}
    (h : trans l (Pool.run base s) r) :
    ∃ act : PAct ι, trans (.val act) (s.actions base) .stuck ∧
      ((∃ s', act = .step s' ∧ l = .tau ∧ r = .guard (Pool.run base s')) ∨
       (∃ a s', act = .act a s' ∧ l = comm a ∧ r = .guard (Pool.run base s'))) := by
  obtain ⟨s', hs, hr⟩ := trans_run_iff.1 h
  cases l with
  | val x => exact False.elim hs
  | tau => exact ⟨_, hs, .inl ⟨_, rfl, rfl, hr⟩⟩
  | obs a x => cases x; exact ⟨_, hs, .inr ⟨_, _, rfl, rfl, hr⟩⟩

theorem trans_run {s : Pool ι} {act : PAct ι} {l : Label.{0,0} ActionE} {r}
    (h : trans (.val act) (s.actions base) .stuck)
    (hr : (∃ s', act = .step s' ∧ l = .tau ∧ r = .guard (Pool.run base s')) ∨
       (∃ a s', act = .act a s' ∧ l = comm a ∧ r = .guard (Pool.run base s'))) :
    trans l (Pool.run base s) r := by
  rcases hr with ⟨s', rfl, rfl, rfl⟩ | ⟨a, s', rfl, rfl, rfl⟩ <;>
    exact trans_run_iff.2 ⟨_, h, rfl⟩

private theorem br2_bind {X Y : Type} (s t : CTree.{0,0} ActionE ccsC X)
    (k : X → CTree.{0,0} ActionE ccsC Y) :
    CTree.br2 s t >>= k = CTree.br2 (s >>= k) (t >>= k) := by
  simp only [CTree.br2, br'_bind]
  congr 1
  funext x
  split <;> rfl

private theorem when_bind {X Y : Type} {t : CTree.{0,0} ActionE ccsC X} {b : Bool}
    {k : X → CTree.{0,0} ActionE ccsC Y} :
    (if b then t else .stuck) >>= k = if b then t >>= k else .stuck := by
  cases b <;> rfl

theorem trans_parabangAt_iff {P Q : ccs} {s : Pool Bool} {l : Label.{0,0} ActionE} {r} :
    let base := fun b : Bool ↦ if b then P else Q
    let fresh := Pool.leaf false []
    trans l (parabangAt P Q s) r ↔
    (∃ s', Pool.Move base s l s' ∧ r = .guard (parabangAt P Q s')) ∨
    (∃ t', Pool.Move base fresh l t' ∧ r = .guard (parabangAt P Q (.par s t'))) ∨
    (∃ s' t' a b, Pool.Move base s (comm a) s' ∧ Pool.Move base fresh (comm b) t' ∧
      are_opposite a b ∧ l = .tau ∧ r = .guard (parabangAt P Q (.par s' t'))) ∨
    (∃ t' u' a b, Pool.Move base fresh (comm a) t' ∧ Pool.Move base fresh (comm b) u' ∧
      are_opposite a b ∧ l = .tau ∧ r = .guard (parabangAt P Q (.par s (.par t' u')))) := by
  dsimp only
  rw [parabangAt, trans_iter]
  simp only [br2_bind, trans_br2_iff, bind_assoc, read_actions, when_bind, step_bind, vis_bind,
    pure_bind', takes_step, takes_action, trans_when, stuck_bind, disabled, and_false, exists_false,
    false_or, CTree.iterK, ← parabangAt.eq_def]
  cases l with
  | val x => simp [Pool.Move, comm]
  | tau =>
    simp only [comm, reduceCtorEq, false_and, false_or, true_and]
    grind
  | obs a x =>
    cases x
    simp only [comm, reduceCtorEq, false_and, and_false, exists_false, false_or]
    grind

theorem run_leaf (base : ι → ccs) (i : ι) : ∀ p : ccsPath,
    Pool.run base (.leaf i p) ~ (base i).after p := by
  coinduction R hR ih
  intro p
  constructor
  · intro l r hr
    obtain ⟨s', hm, rfl⟩ := trans_run_iff.1 hr
    obtain ⟨q, rfl, hq⟩ := move_leaf_inv hm
    exact ⟨l, _, hq, sbisim_clos_sb hR _ _ _ _ (sb_guard _) (ih q) (sbisim_refl _), rfl⟩
  · intro l r hr
    obtain ⟨q, hq, rfl⟩ := move_leaf (base := base) (i := i) (p := p) hr
    exact ⟨l, _, trans_run_iff.2 ⟨_, hq, rfl⟩,
      sbisim_clos_sb hR _ _ _ _ (sb_guard _) (ih q) (sbisim_refl _), rfl⟩

/-- A bisimilar subpool may be used as a single leaf on either side. -/
inductive Pool.Matches (base : ι → ccs) (base' : κ → ccs) : Pool ι → Pool κ → Prop
  | atom {s t} : Pool.run base s ~ Pool.run base' t → Matches base base' s t
  | par {s t s' t'} : Matches base base' s s' → Matches base base' t t' →
      Matches base base' (.par s t) (.par s' t')

theorem Pool.Matches.leaf {i : ι} {j : κ} {p q : ccsPath}
    (h : (base i).after p ~ (base' j).after q) : Pool.Matches base base' (.leaf i p) (.leaf j q) :=
  .atom (sbisim_trans (run_leaf _ _ _) (sbisim_trans h (sbisim_symm (run_leaf _ _ _))))

private theorem Pool.Matches.swap {s t} (h : Pool.Matches base base' s t) :
    Matches base' base t s := by
  induction h with
  | atom h => exact .atom (sbisim_symm h)
  | par _ _ hs ht => exact .par hs ht

private theorem match_run_move {s t s' l} (h : Pool.run base s ~ Pool.run base' t)
    (hm : Pool.Move base s l s') :
    ∃ t', Pool.Move base' t l t' ∧ Pool.run base s' ~ Pool.run base' t' := by
  obtain ⟨_, r, hr, hsr, rfl⟩ := (sbisim_unfold.1 h).1 _ _ (trans_run_iff.2 ⟨_, hm, rfl⟩)
  obtain ⟨t', ht, rfl⟩ := trans_run_iff.1 hr
  exact ⟨t', ht, sbisim_trans (sbisim_symm (sb_guard _)) (sbisim_trans hsr (sb_guard _))⟩

private theorem Pool.Matches.move {s t} (h : Pool.Matches base base' s t) {s' l}
    (hm : Pool.Move base s l s') : ∃ t', Pool.Move base' t l t' ∧ Matches base base' s' t' := by
  induction h generalizing l s' with
  | atom h =>
    obtain ⟨t', ht, he⟩ := match_run_move h hm
    exact ⟨t', ht, .atom he⟩
  | par hs ht ihs iht =>
    rcases move_par_iff.1 hm with ⟨_, h, rfl⟩ | ⟨_, h, rfl⟩ | ⟨_, _, a, b, h₁, h₂, hop, rfl, rfl⟩
    · obtain ⟨v, hv, he⟩ := ihs h
      exact ⟨_, move_par_iff.2 (.inl ⟨_, hv, rfl⟩), .par he ht⟩
    · obtain ⟨v, hv, he⟩ := iht h
      exact ⟨_, move_par_iff.2 (.inr (.inl ⟨_, hv, rfl⟩)), .par hs he⟩
    · obtain ⟨v, hv, he⟩ := ihs h₁
      obtain ⟨w, hw, hf⟩ := iht h₂
      exact ⟨_, move_par_iff.2 (.inr (.inr ⟨_, _, a, b, hv, hw, hop, rfl, rfl⟩)), .par he hf⟩

theorem run_congr : ∀ {s t}, Pool.Matches base base' s t → Pool.run base s ~ Pool.run base' t := by
  coinduction R hR ih
  intro s t h
  constructor
  · intro l r hr
    obtain ⟨s', hm, rfl⟩ := trans_run_iff.1 hr
    obtain ⟨t', ht, he⟩ := h.move hm
    exact ⟨l, _, trans_run_iff.2 ⟨_, ht, rfl⟩,
      sbisim_clos_sb hR _ _ _ _ (sb_guard _) (ih he) (sbisim_symm (sb_guard _)), rfl⟩
  · intro l r hr
    obtain ⟨t', hm, rfl⟩ := trans_run_iff.1 hr
    obtain ⟨s', hs, he⟩ := h.swap.move hm
    exact ⟨l, _, trans_run_iff.2 ⟨_, hs, rfl⟩,
      sbisim_clos_sb hR _ _ _ _ (sb_guard _) (ih he.swap) (sbisim_symm (sb_guard _)), rfl⟩

theorem run_par (base : ι → ccs) (s t : Pool ι) :
    Pool.run base (.par s t) ~ para (Pool.run base s) (Pool.run base t) := by
  apply run_congr
  apply Pool.Matches.par <;> apply Pool.Matches.atom <;> exact sbisim_symm (run_leaf _ _ _)

private abbrev pairBase (P Q : ccs) (b : Bool) : ccs := if b then P else Q

private theorem match_parabang {P Q P' Q' : ccs} {s t : Pool Bool} {l r}
    (hs : Pool.Matches (pairBase P Q) (pairBase P' Q') s t) (hq : Q ~ Q')
    (hr : trans l (parabangAt P Q s) r) :
    ∃ s' t', r = .guard (parabangAt P Q s') ∧ trans l (parabangAt P' Q' t)
      (.guard (parabangAt P' Q' t')) ∧ Pool.Matches (pairBase P Q) (pairBase P' Q') s' t' := by
  have fresh : Pool.Matches (pairBase P Q) (pairBase P' Q') (.leaf false []) (.leaf false []) :=
    .leaf hq
  rcases trans_parabangAt_iff.1 hr with ⟨_, hm, rfl⟩ | ⟨_, hm, rfl⟩ |
    ⟨_, _, a, b, hm, hn, hop, rfl, rfl⟩ | ⟨_, _, a, b, hm, hn, hop, rfl, rfl⟩
  · obtain ⟨v, hv, he⟩ := hs.move hm
    exact ⟨_, _, rfl, trans_parabangAt_iff.2 (.inl ⟨_, hv, rfl⟩), he⟩
  · obtain ⟨v, hv, he⟩ := fresh.move hm
    exact ⟨_, _, rfl, trans_parabangAt_iff.2 (.inr (.inl ⟨_, hv, rfl⟩)), .par hs he⟩
  · obtain ⟨v, hv, he⟩ := hs.move hm
    obtain ⟨w, hw, hf⟩ := fresh.move hn
    exact ⟨_, _, rfl,
      trans_parabangAt_iff.2 (.inr (.inr (.inl ⟨_, _, a, b, hv, hw, hop, rfl, rfl⟩))),
      .par he hf⟩
  · obtain ⟨v, hv, he⟩ := fresh.move hm
    obtain ⟨w, hw, hf⟩ := fresh.move hn
    exact ⟨_, _, rfl,
      trans_parabangAt_iff.2 (.inr (.inr (.inr ⟨_, _, a, b, hv, hw, hop, rfl, rfl⟩))),
      .par hs (.par he hf)⟩

theorem parabangAt_congr {P Q P' Q' : ccs} {s t : Pool Bool}
    (hs : Pool.run (fun b : Bool ↦ if b then P else Q) s ~
          Pool.run (fun b : Bool ↦ if b then P' else Q') t) (hq : Q ~ Q') :
    parabangAt P Q s ~ parabangAt P' Q' t := by
  suffices ∀ {s t}, Pool.Matches (pairBase P Q) (pairBase P' Q') s t →
        parabangAt P Q s ~ parabangAt P' Q' t from this (.atom hs)
  coinduction R hR ih
  intro s t h
  constructor
  · intro l r hr
    obtain ⟨s', t', rfl, ht, he⟩ := match_parabang h hq hr
    exact ⟨l, _, ht, sbisim_clos_sb hR _ _ _ _ (sb_guard _) (ih he) (sbisim_symm (sb_guard _)), rfl⟩
  · intro l r hr
    obtain ⟨t', s', rfl, ht, he⟩ := match_parabang h.swap (sbisim_symm hq) hr
    exact ⟨l, _, ht,
      sbisim_clos_sb hR _ _ _ _ (sb_guard _) (ih he.swap) (sbisim_symm (sb_guard _)), rfl⟩

theorem parabangAt_run (P Q : ccs) (s : Pool Bool) :
    parabangAt P Q s ~ parabang (Pool.run (fun b : Bool ↦ if b then P else Q) s) Q := by
  apply parabangAt_congr _ (sbisim_refl Q)
  exact sbisim_symm (run_leaf _ _ _)

end Examples.CCS
