/- SPDX-License-Identifier: MIT -/
module

public import Examples.CCS.Denotation.Pool

/-! Transitions and algebra of CCS prefix, restriction, choice and parallel (← CCS/Denotation.v). -/

@[expose] public section
namespace Examples.CCS
open CTree FixedPoint
open scoped CCSNotationsSem

variable {p p' q q' r : ccs} {l : Label.{0,0} ActionE} {a b : action} {c : chan}

theorem trans_prefix_inv (h : trans l («prefix» a p) p') : p' = p ∧ l = comm a := by
  obtain ⟨⟨⟩, rfl, rfl⟩ := trans_vis_inv h
  exact ⟨rfl, rfl⟩

theorem trans_prefix (a : action) (p : ccs) : trans (comm a) («prefix» a p) p :=
  trans_vis (E := ActionE) (e := a) () (fun _ ↦ p)

def can_comm (c : chan) : Label.{0,0} ActionE → Bool
  | .obs (.Send d) _ | .obs (.Rcv d) _ => decide (c ≠ d)
  | _ => true

theorem trans_hnew_inv {t : CTree.{0,0} ActionE ccsC Unit} (h : trans l (h_new c a) t) :
    l = comm a ∧ can_comm c l = true ∧ t ~ (pure () : CTree ActionE ccsC Unit) := by
  cases a with
  | Send d | Rcv d =>
    by_cases hd : c = d
    · simp [h_new, hd] at h; exact (trans_stuck_inv h).elim
    · simp [h_new, hd, CTree.trigger] at h
      obtain ⟨⟨⟩, rfl, rfl⟩ := trans_vis_inv h
      exact ⟨rfl, by simp [can_comm, hd], sbisim_refl _⟩

private theorem head_new (c : chan) (p : ccs) :
    (new c p).head = match p.head with
      | .ret r => nomatch r
      | .stuck => .stuck
      | .step q => .step (.guard (new c q))
      | .guard q => .guard (new c q)
      | .vis e k => if can_comm c (comm e) then .vis e fun x ↦ .guard (new c (k x)) else .stuck
      | .br e k => .br e fun x ↦ .guard (new c (k x)) := by
  unfold new
  rw [head_interp]
  cases p.head <;> try rfl
  case ret r => exact nomatch r
  case vis e k => cases e <;> simp [h_new, can_comm, comm] <;> split <;> simp_all

theorem trans_new (h : trans l p p') (hc : can_comm c l = true) :
    ∃ r, trans l (new c p) r ∧ r ~ new c p' := by
  suffices hh : trans l (new c p) (.guard (new c p')) from ⟨_, hh, sb_guard _⟩
  rw [trans_iff_headStep] at h
  generalize he : p.head = o at h
  induction h using HeadStep.induct generalizing p with
  | br x _ ih =>
    rw [trans_iff_headStep, head_new, he]; exact trans.br x (.guard (ih hc rfl))
  | guard _ ih =>
    rw [trans_iff_headStep, head_new, he]; exact trans.guard (ih hc rfl)
  | step => rw [trans_iff_headStep, head_new, he]; exact .step
  | @obs e k x =>
    cases x
    change can_comm c (comm e) = true at hc
    rw [trans_iff_headStep, head_new, he]
    change HeadStep (comm e) (if can_comm c (comm e) then _ else _) _
    simp only [hc, ite_true]
    exact trans.obs (E := ActionE) (e := e) ()
  | val => contradiction

theorem trans_new_inv (h : trans l (new c p) r) :
    ∃ q, can_comm c l = true ∧ trans l p q ∧ r ~ new c q := by
  obtain ⟨n, hn⟩ := trans_iff_exists_within.1 h
  clear h
  induction n using Nat.strong_induction_on generalizing l p r with
  | ind n ih =>
    unfold transWithin at hn
    rw [head_new] at hn
    cases he : p.head <;> rw [he] at hn
    case ret x => exact nomatch x
    case stuck => cases hn
    case step q => cases hn; exact ⟨_, rfl, (exposes_iff_head.2 he).trans_iff.2 .step, sb_guard _⟩
    case guard q =>
      cases hn with
      | guard h =>
        obtain ⟨z, hc, hz, hr⟩ := ih _ (Nat.lt_succ_self _) h
        exact ⟨z, hc, (exposes_iff_head.2 he).trans_iff.2 (trans.guard hz), hr⟩
    case br d k =>
      cases hn with
      | br x h =>
        cases h with
        | guard h =>
          obtain ⟨z, hc, hz, hr⟩ := ih _ (by omega) h
          exact ⟨z, hc, (exposes_iff_head.2 he).trans_iff.2 (trans.br x hz), hr⟩
    case vis e k =>
      change HeadStep.Within n l (if can_comm c (comm e) then _ else _) r at hn
      split at hn
      · rename_i hc
        cases hn with
        | obs x =>
          cases x
          exact ⟨_, hc, (exposes_iff_head.2 he).trans_iff.2 (trans.obs (E := ActionE) (e := e) ()),
            sb_guard _⟩
      · cases hn

theorem trans_plus_inv (h : trans l (plus p q) r) :
    (∃ p', trans l p p' ∧ r = p') ∨ (∃ q', trans l q q' ∧ r = q') :=
  (trans_br2_inv h).imp (fun hp ↦ ⟨r, hp, rfl⟩) (fun hq ↦ ⟨r, hq, rfl⟩)

theorem trans_plusL (h : trans l p r) : trans l (plus p q) r := trans_br2_l h

theorem trans_plusR (h : trans l q r) : trans l (plus p q) r := trans_br2_r h

variable {R : Rel ccs ccs}

theorem prefix_st (a : action) (hR : Chain (sb Eq) R) (h : R p q) :
    R («prefix» a p) («prefix» a q) := vis_chain hR a fun _ ↦ h

private theorem sb_of_forward (hR : Chain (sb Eq) R) {p q : ccs}
    (f : ∀ l r, trans l p r → ∃ z, trans l q z ∧ R r z)
    (g : ∀ l z, trans l q z → ∃ r, trans l p r ∧ R z r) : sb Eq R p q :=
  ⟨fun l r h ↦ let ⟨z, hz, hr⟩ := f l r h; ⟨l, z, hz, hr, rfl⟩,
   fun l z h ↦ let ⟨r, hr, hz⟩ := g l z h
     ⟨l, r, hr, sb_chain_symm (fun _ _ e ↦ e.symm) hR _ _ hz, rfl⟩⟩

private theorem close_sb (hR : Chain (sb Eq) R) {x y x' y' : ccs}
    (hx : x ~ x') (h : R x' y') (hy : y ~ y') : R x y :=
  sbisim_clos_sb hR _ _ _ _ hx h (sbisim_symm hy)

theorem ctx_new_st (c : chan) (hR : Chain (sb Eq) R) (h : R p q) : R (new c p) (new c q) := by
  induction hR generalizing p q with
  | inf _ ih => exact Rel.sInf_apply.2 fun S hS ↦ ih S hS (Rel.sInf_apply.1 h S hS)
  | @step S hR ih =>
    have f {p q : ccs} (h : sb Eq S p q) (l r) (ht : trans l (new c p) r) :
        ∃ z, trans l (new c q) z ∧ S r z := by
      obtain ⟨p', hc, hp, hr⟩ := trans_new_inv ht
      obtain ⟨_, q', hq, hpq, rfl⟩ := h.1 _ _ hp
      obtain ⟨z, hz, hzr⟩ := trans_new hq hc
      exact ⟨z, hz, close_sb hR hr (ih hpq) hzr⟩
    exact sb_of_forward hR (f h) (f (sb_chain_symm (fun _ _ e ↦ e.symm) (.step hR) _ _ h))

theorem ctx_plus_t (hR : Chain (sb Eq) R) (hp : R p p') (hq : R q q') :
    R (plus p q) (plus p' q') := by
  induction hR with
  | inf _ ih =>
    exact Rel.sInf_apply.2 fun S hS ↦ ih S hS (Rel.sInf_apply.1 hp S hS) (Rel.sInf_apply.1 hq S hS)
  | @step S hR _ =>
    have f {p p' q q' : ccs} (hp : sb Eq S p p') (hq : sb Eq S q q') (l r)
        (h : trans l (plus p q) r) : ∃ z, trans l (plus p' q') z ∧ S r z := by
      rcases trans_br2_inv h with h | h
      · obtain ⟨_, z, hz, hr, rfl⟩ := hp.1 _ _ h; exact ⟨z, trans_plusL (q := q') hz, hr⟩
      · obtain ⟨_, z, hz, hr, rfl⟩ := hq.1 _ _ h; exact ⟨z, trans_plusR (p := p') hz, hr⟩
    have symm := sb_chain_symm (fun _ _ e ↦ e.symm) (.step hR)
    exact sb_of_forward hR (f hp hq) (f (symm _ _ hp) (symm _ _ hq))

theorem plsC (p q : ccs) : plus p q ~ plus q p := br2_commut p q
theorem plsA (p q r : ccs) : plus p (plus q r) ~ plus (plus p q) r := sbisim_symm (br2_assoc p q r)
theorem pls0p (p : ccs) : plus nil p ~ p := br2_stuck_l p
theorem plsp0 (p : ccs) : plus p nil ~ p := br2_stuck_r p
theorem plsidem (p : ccs) : plus p p ~ p := br2_idem p

theorem are_opposite_sym (h : are_opposite a b) : are_opposite b a := by
  cases a <;> cases b <;> simp_all [are_opposite, eqb_action, op]

private abbrev pairBase (p q : ccs) (b : Bool) : ccs := if b then p else q

private theorem pair_residual (p q : ccs) (x y : ccsPath) :
    (Pool.run (pairBase p q) (.par (.leaf true x) (.leaf false y))).guard ~
      (p.after x ∥ q.after y) := by
  apply sbisim_trans (sb_guard _)
  apply run_congr
  exact .par (.leaf (sbisim_refl _)) (.leaf (sbisim_refl _))

private theorem pair_move {x y : ccsPath} (h : Pool.Move (pairBase p q)
    (.par (.leaf true []) (.leaf false [])) l (.par (.leaf true x) (.leaf false y))) :
    ∃ r, trans l (p ∥ q) r ∧ r ~ (p.after x ∥ q.after y) :=
  ⟨_, trans_run_iff.2 ⟨_, h, rfl⟩, pair_residual _ _ _ _⟩

theorem trans_paraL (h : trans l p p') : ∃ r, trans l (p ∥ q) r ∧ r ~ (p' ∥ q) := by
  obtain ⟨x, hx, rfl⟩ := move_leaf (base := pairBase p q) (i := true) (p := []) h
  exact pair_move (y := []) (move_par_iff.2 (.inl ⟨_, hx, rfl⟩))

theorem trans_paraR (h : trans l q q') : ∃ r, trans l (p ∥ q) r ∧ r ~ (p ∥ q') := by
  obtain ⟨y, hy, rfl⟩ := move_leaf (base := pairBase p q) (i := false) (p := []) h
  exact pair_move (x := []) (move_par_iff.2 (.inr (.inl ⟨_, hy, rfl⟩)))

theorem trans_paraSynch (hp : trans (comm a) p p') (hq : trans (comm b) q q')
    (hop : are_opposite a b) : ∃ r, trans .tau (p ∥ q) r ∧ r ~ (p' ∥ q') := by
  obtain ⟨x, hx, rfl⟩ := move_leaf (base := pairBase p q) (i := true) (p := []) hp
  obtain ⟨y, hy, rfl⟩ := move_leaf (base := pairBase p q) (i := false) (p := []) hq
  exact pair_move (move_par_iff.2 (.inr (.inr ⟨_, _, a, b, hx, hy, hop, rfl, rfl⟩)))

theorem trans_para_inv (h : trans l (p ∥ q) r) :
    (∃ p', trans l p p' ∧ r ~ (p' ∥ q)) ∨
    (∃ q', trans l q q' ∧ r ~ (p ∥ q')) ∨
    (∃ p' q' a b, trans (comm a) p p' ∧ trans (comm b) q q' ∧ are_opposite a b ∧
      l = .tau ∧ r ~ (p' ∥ q')) := by
  obtain ⟨_, hm, rfl⟩ := trans_run_iff.1 h
  rcases move_par_iff.1 hm with ⟨s', hs, rfl⟩ | ⟨t', ht, rfl⟩ | ⟨s', t', a, b, hs, ht, ho, rfl, rfl⟩
  · obtain ⟨x, rfl, hx⟩ := move_leaf_inv hs
    exact .inl ⟨_, hx, pair_residual p q x []⟩
  · obtain ⟨y, rfl, hy⟩ := move_leaf_inv ht
    exact .inr (.inl ⟨_, hy, pair_residual p q [] y⟩)
  · obtain ⟨x, rfl, hx⟩ := move_leaf_inv hs
    obtain ⟨y, rfl, hy⟩ := move_leaf_inv ht
    exact .inr (.inr ⟨_, _, a, b, hx, hy, ho, rfl, pair_residual p q x y⟩)

theorem ctx_para_t (hR : Chain (sb Eq) R) (hp : R p p') (hq : R q q') :
    R (p ∥ q) (p' ∥ q') := by
  induction hR generalizing p p' q q' with
  | inf _ ih =>
    exact Rel.sInf_apply.2 fun S hS ↦ ih S hS (Rel.sInf_apply.1 hp S hS) (Rel.sInf_apply.1 hq S hS)
  | @step S hS ih =>
    have f {p p' q q' : ccs} (hp : sb Eq S p p') (hq : sb Eq S q q') (l r)
        (h : trans l (p ∥ q) r) : ∃ z, trans l (p' ∥ q') z ∧ S r z := by
      rcases trans_para_inv h with ⟨_, ht, hr⟩ | ⟨_, ht, hr⟩ | ⟨_, _, a, b, ht, hu, ho, rfl, hr⟩
      · obtain ⟨_, u, hu, hs, rfl⟩ := hp.1 _ _ ht
        obtain ⟨z, hz, he⟩ := trans_paraL (q := q') hu
        exact ⟨z, hz, close_sb hS hr (ih hs (b_chain hS _ _ hq)) he⟩
      · obtain ⟨_, u, hu, hs, rfl⟩ := hq.1 _ _ ht
        obtain ⟨z, hz, he⟩ := trans_paraR (p := p') hu
        exact ⟨z, hz, close_sb hS hr (ih (b_chain hS _ _ hp) hs) he⟩
      · obtain ⟨_, _, ht', hs, hl⟩ := hp.1 _ _ ht
        obtain ⟨_, _, hu', hs', hl'⟩ := hq.1 _ _ hu
        subst_vars
        obtain ⟨z, hz, he⟩ := trans_paraSynch ht' hu' ho
        exact ⟨z, hz, close_sb hS hr (ih hs hs') he⟩
    have symm := sb_chain_symm (fun _ _ e ↦ e.symm) (.step hS)
    exact sb_of_forward hS (f hp hq) (f (symm _ _ hp) (symm _ _ hq))

private theorem para_congr (hp : p ~ p') (hq : q ~ q') : (p ∥ q) ~ (p' ∥ q') :=
  ctx_para_t (gfp_chain _) hp hq

/-- An abstract transition: its requested residual need only be bisimilar to the actual one. -/
private def Takes (p : ccs) (l : Label ActionE) (r : ccs) : Prop :=
  ∃ z, trans l p z ∧ z ~ r

private theorem Takes.ofTrans (h : trans l p r) : Takes p l r := ⟨r, h, sbisim_refl _⟩

private theorem Takes.left (h : Takes p l p') (q : ccs) : Takes (p ∥ q) l (p' ∥ q) := by
  obtain ⟨_, ht, hp⟩ := h
  obtain ⟨z, hz, h⟩ := trans_paraL (q := q) ht
  exact ⟨z, hz, sbisim_trans h (para_congr hp (sbisim_refl _))⟩

private theorem Takes.right (p : ccs) (h : Takes q l q') : Takes (p ∥ q) l (p ∥ q') := by
  obtain ⟨_, ht, hq⟩ := h
  obtain ⟨z, hz, h⟩ := trans_paraR (p := p) ht
  exact ⟨z, hz, sbisim_trans h (para_congr (sbisim_refl _) hq)⟩

private theorem Takes.sync (h : Takes p (comm a) p') (h' : Takes q (comm b) q')
    (hop : are_opposite a b) : Takes (p ∥ q) .tau (p' ∥ q') := by
  obtain ⟨_, ht, hp⟩ := h
  obtain ⟨_, ht', hq⟩ := h'
  obtain ⟨z, hz, h⟩ := trans_paraSynch ht ht' hop
  exact ⟨z, hz, sbisim_trans h (para_congr hp hq)⟩

private theorem Takes.matching (h : Takes q l q') (hR : Chain (sb Eq) R)
    (hp : r ~ p') (hr : R p' q') : ∃ z, trans l q z ∧ R r z :=
  let ⟨z, hz, he⟩ := h; ⟨z, hz, close_sb hR hp hr he⟩

theorem paraC (p q : ccs) : (p ∥ q) ~ (q ∥ p) := by
  revert p q
  coinduction S hS ih
  intro p q
  have f (p q : ccs) (l r) (ht : trans l (p ∥ q) r) : ∃ z, trans l (q ∥ p) z ∧ S r z := by
    rcases trans_para_inv ht with ⟨p', hp, hr⟩ | ⟨q', hq, hr⟩ | ⟨p', q', _, _, hp, hq, ho, rfl, hr⟩
    · exact (Takes.right q (.ofTrans hp)).matching hS hr (ih _ _)
    · exact (Takes.left (.ofTrans hq) p).matching hS hr (ih _ _)
    · exact (Takes.sync (.ofTrans hq) (.ofTrans hp) (are_opposite_sym ho)).matching hS hr (ih _ _)
  exact sb_of_forward hS (f p q) (f q p)

theorem para0p (p : ccs) : (nil ∥ p) ~ p := by
  revert p
  coinduction S hS ih
  intro p
  constructor
  · intro l r ht
    rcases trans_para_inv ht with ⟨_, hp, _⟩ | ⟨q, hq, hr⟩ | ⟨_, _, _, _, hp, _⟩
    · exact (trans_stuck_inv hp).elim
    · exact ⟨l, q, hq, close_sb hS hr (ih q) (sbisim_refl _), rfl⟩
    · exact (trans_stuck_inv hp).elim
  · intro l r ht
    obtain ⟨z, hz, hr⟩ := trans_paraR (p := nil) ht
    exact ⟨l, z, hz, close_sb hS hr (ih r) (sbisim_refl _), rfl⟩

theorem parap0 (p : ccs) : (p ∥ nil) ~ p := sbisim_trans (paraC _ _) (para0p p)

/-- Exchanging two components across a nested parallel takes the same simulation both ways. -/
private theorem para_exchange (p q r : ccs) : (p ∥ (q ∥ r)) ~ (q ∥ (p ∥ r)) := by
  revert p q r
  coinduction S hS ih
  intro p q r
  have f (p q r : ccs) (l z) (ht : trans l (p ∥ (q ∥ r)) z) :
      ∃ w, trans l (q ∥ (p ∥ r)) w ∧ S z w := by
    rcases trans_para_inv ht with ⟨p', hp, hz⟩ | ⟨_, hqr, hz⟩ | ⟨p', _, a, b, hp, hqr, ho, rfl, hz⟩
    · exact (Takes.right q (Takes.left (.ofTrans hp) r)).matching hS hz (ih _ _ _)
    · rcases trans_para_inv hqr with
        ⟨q', hq, hy⟩ | ⟨r', hr, hy⟩ | ⟨q', r', _, _, hq, hr, ho, rfl, hy⟩
      · exact (Takes.left (.ofTrans hq) (p ∥ r)).matching hS
          (sbisim_trans hz (para_congr (sbisim_refl _) hy)) (ih _ _ _)
      · exact (Takes.right q (Takes.right p (.ofTrans hr))).matching hS
          (sbisim_trans hz (para_congr (sbisim_refl _) hy)) (ih _ _ _)
      · exact (Takes.sync (.ofTrans hq) (Takes.right p (.ofTrans hr)) ho).matching hS
          (sbisim_trans hz (para_congr (sbisim_refl _) hy)) (ih _ _ _)
    · rcases trans_para_inv hqr with ⟨q', hq, hy⟩ | ⟨r', hr, hy⟩ | ⟨_, _, _, _, _, _, _, h, _⟩
      · exact (Takes.sync (.ofTrans hq) (Takes.left (.ofTrans hp) r)
          (are_opposite_sym ho)).matching hS (sbisim_trans hz (para_congr (sbisim_refl _) hy))
          (ih _ _ _)
      · exact (Takes.right q (Takes.sync (.ofTrans hp) (.ofTrans hr) ho)).matching hS
          (sbisim_trans hz (para_congr (sbisim_refl _) hy)) (ih _ _ _)
      · cases h
  exact sb_of_forward hS (f p q r) (f q p r)

theorem paraA (p q r : ccs) : (p ∥ (q ∥ r)) ~ ((p ∥ q) ∥ r) :=
  sbisim_trans (para_congr (sbisim_refl p) (paraC q r))
    (sbisim_trans (para_exchange p r q) (paraC r (p ∥ q)))

end Examples.CCS
