/- SPDX-License-Identifier: MIT -/
module

public import Examples.CCS.Denotation.Para

/-! Replication and the denotation of CCS terms (← CCS/Denotation.v). -/

@[expose] public section
namespace Examples.CCS
open CTree FixedPoint
open scoped CCSNotationsSem

private abbrev roots (p q : ccs) (b : Bool) : ccs := if b then p else q

private def Pool.tree (base : Bool → ccs) : Pool Bool → ccs
  | .leaf i path => (base i).after path
  | .par s t => s.tree base ∥ t.tree base

private theorem run_tree (base : Bool → ccs) (s : Pool Bool) : Pool.run base s ~ s.tree base := by
  induction s with
  | leaf i p => exact run_leaf base i p
  | par s t ih jh => exact sbisim_trans (run_par base s t) (ctx_para_t (gfp_chain _) ih jh)

private theorem pb_residual (p q : ccs) (s : Pool Bool) :
    CTree.guard (parabangAt p q s) ~ parabang (s.tree (roots p q)) q :=
  sb_guard_l (parabangAt_congr (sbisim_trans (run_tree _ _) (sbisim_symm
    (run_leaf (roots (s.tree (roots p q)) q) true []))) (sbisim_refl q))

theorem trans_parabangL {p p' q : ccs} {l} (hp : trans l p p') :
    ∃ r, trans l (parabang p q) r ∧ r ~ parabang p' q := by
  obtain ⟨i, hi, rfl⟩ := move_leaf (base := roots p q) (i := true) (p := []) hp
  exact ⟨_, trans_parabangAt_iff.2 (.inl ⟨_, hi, rfl⟩), pb_residual p q (.leaf true i)⟩

theorem trans_parabangR {p q q' : ccs} {l} (hq : trans l q q') :
    ∃ r, trans l (parabang p q) r ∧ r ~ parabang (p ∥ q') q := by
  obtain ⟨j, hj, rfl⟩ := move_leaf (base := roots p q) (i := false) (p := []) hq
  exact ⟨_, trans_parabangAt_iff.2 (.inr (.inl ⟨_, hj, rfl⟩)),
    pb_residual p q (.par (.leaf true []) (.leaf false j))⟩

theorem trans_parabangSL {p p' q q' : ccs} {a b} (hop : are_opposite a b)
    (hp : trans (comm a) p p') (hq : trans (comm b) q q') :
    ∃ r, trans .tau (parabang p q) r ∧ r ~ parabang (p' ∥ q') q := by
  obtain ⟨i, hi, rfl⟩ := move_leaf (base := roots p q) (i := true) (p := []) hp
  obtain ⟨j, hj, rfl⟩ := move_leaf (base := roots p q) (i := false) (p := []) hq
  exact ⟨_, trans_parabangAt_iff.2 (.inr (.inr (.inl ⟨_, _, a, b, hi, hj, hop, rfl, rfl⟩))),
    pb_residual p q (.par (.leaf true i) (.leaf false j))⟩

theorem trans_parabangSR {p q q' q'' : ccs} {a b} (hop : are_opposite a b)
    (hq : trans (comm a) q q') (hq' : trans (comm b) q q'') :
    ∃ r, trans .tau (parabang p q) r ∧ r ~ parabang (p ∥ (q' ∥ q'')) q := by
  obtain ⟨i, hi, rfl⟩ := move_leaf (base := roots p q) (i := false) (p := []) hq
  obtain ⟨j, hj, rfl⟩ := move_leaf (base := roots p q) (i := false) (p := []) hq'
  exact ⟨_, trans_parabangAt_iff.2 (.inr (.inr (.inr ⟨_, _, a, b, hi, hj, hop, rfl, rfl⟩))),
    pb_residual p q (.par (.leaf true []) (.par (.leaf false i) (.leaf false j)))⟩

theorem trans_parabang_inv {p q r : ccs} {l} (hr : trans l (parabang p q) r) :
    (∃ p', trans l p p' ∧ r ~ parabang p' q) ∨
    (∃ q', trans l q q' ∧ r ~ parabang (p ∥ q') q) ∨
    (∃ a b p' q', trans (comm a) p p' ∧ trans (comm b) q q' ∧ are_opposite a b ∧
      l = .tau ∧ r ~ parabang (p' ∥ q') q) ∨
    (∃ a b q' q'', trans (comm a) q q' ∧ trans (comm b) q q'' ∧ are_opposite a b ∧
      l = .tau ∧ r ~ parabang (p ∥ (q' ∥ q'')) q) := by
  rcases trans_parabangAt_iff.1 hr with ⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩ |
    ⟨s, t, a, b, hs, ht, hop, rfl, rfl⟩ | ⟨s, t, a, b, hs, ht, hop, rfl, rfl⟩
  · obtain ⟨i, rfl, hi⟩ := move_leaf_inv hs
    exact .inl ⟨_, hi, pb_residual p q (.leaf true i)⟩
  · obtain ⟨j, rfl, hj⟩ := move_leaf_inv ht
    exact .inr (.inl ⟨_, hj, pb_residual p q (.par (.leaf true []) (.leaf false j))⟩)
  · obtain ⟨i, rfl, hi⟩ := move_leaf_inv hs
    obtain ⟨j, rfl, hj⟩ := move_leaf_inv ht
    exact .inr (.inr (.inl ⟨a, b, _, _, hi, hj, hop, rfl,
      pb_residual p q (.par (.leaf true i) (.leaf false j))⟩))
  · obtain ⟨i, rfl, hi⟩ := move_leaf_inv hs
    obtain ⟨j, rfl, hj⟩ := move_leaf_inv ht
    exact .inr (.inr (.inr ⟨a, b, _, _, hi, hj, hop, rfl,
      pb_residual p q (.par (.leaf true []) (.par (.leaf false i) (.leaf false j)))⟩))

private abbrev Arrives (l : Label ActionE) (p r : ccs) := ∃ t, trans l p t ∧ t ~ r
private abbrev Reply (R : Rel ccs ccs) (l : Label ActionE) (p r : ccs) :=
  ∃ t, trans l p t ∧ R r t

private theorem answer {R : Rel ccs ccs} (hR : Chain (sb Eq) R) {p s t r : ccs} {l}
    (ht : Arrives l p t) (hs : s ~ r) (h : R r t) : Reply R l p s := by
  obtain ⟨u, hu, hut⟩ := ht
  exact ⟨u, hu, sbisim_clos_sb hR _ _ _ _ hs h (sbisim_symm hut)⟩

private theorem two_sides {R : Rel ccs ccs} (hR : Chain (sb Eq) R) {p q}
    (hf : ∀ l r, trans l p r → Reply R l q r) (hb : ∀ l r, trans l q r → Reply R l p r) :
    sb Eq R p q := by
  refine ⟨fun l r h ↦ ?_, fun l r h ↦ ?_⟩
  · obtain ⟨s, hs, hrs⟩ := hf l r h
    exact ⟨l, s, hs, hrs, rfl⟩
  · obtain ⟨s, hs, hrs⟩ := hb l r h
    exact ⟨l, s, hs, sb_chain_symm (fun _ _ h ↦ h.symm) hR _ _ hrs, rfl⟩

private theorem transfer {R : Rel ccs ccs} {p q r : ccs} {l}
    (hp : sb Eq R p q) (hr : trans l p r) : Reply R l q r := by
  obtain ⟨_, s, hs, hrs, rfl⟩ := hp.1 _ _ hr
  exact ⟨s, hs, hrs⟩

theorem ctx_parabang_t {R : Rel ccs ccs} (hR : Chain (sb Eq) R) {p p' q q'} :
    R p p' → R q q' → R (parabang p q) (parabang p' q') := by
  let congr (R : Rel ccs ccs) := ∀ {p p' q q'}, R p p' → R q q' →
    R (parabang p q) (parabang p' q')
  apply tower (P := congr) _ _ R hR
  · intro T hT p p' q q' hp hq
    exact Rel.sInf_apply.2 fun S hS ↦ hT S hS (Rel.sInf_apply.1 hp _ hS) (Rel.sInf_apply.1 hq _ hS)
  · intro S hS ih
    have sim {p p' q q' : ccs} (hp : sb Eq S p p') (hq : sb Eq S q q')
        (l) (r) (hr : trans l (parabang p q) r) : Reply S l (parabang p' q') r := by
      have hp₀ := b_chain hS _ _ hp
      have hq₀ := b_chain hS _ _ hq
      rcases trans_parabang_inv hr with ⟨u, hu, he⟩ | ⟨v, hv, he⟩ |
        ⟨a, b, u, v, hu, hv, hop, rfl, he⟩ | ⟨a, b, u, v, hu, hv, hop, rfl, he⟩
      · obtain ⟨u', hu', huu⟩ := transfer hp hu
        exact answer hS (trans_parabangL hu') he (ih huu hq₀)
      · obtain ⟨v', hv', hvv⟩ := transfer hq hv
        exact answer hS (trans_parabangR hv') he (ih (ctx_para_t hS hp₀ hvv) hq₀)
      · obtain ⟨u', hu', huu⟩ := transfer hp hu
        obtain ⟨v', hv', hvv⟩ := transfer hq hv
        exact answer hS (trans_parabangSL hop hu' hv') he (ih (ctx_para_t hS huu hvv) hq₀)
      · obtain ⟨u', hu', huu⟩ := transfer hq hu
        obtain ⟨v', hv', hvv⟩ := transfer hq hv
        exact answer hS (trans_parabangSR hop hu' hv') he
          (ih (ctx_para_t hS hp₀ (ctx_para_t hS huu hvv)) hq₀)
    intro p p' q q' hp hq
    have sym := sb_chain_symm (fun _ _ h ↦ h.symm) hS.step
    exact two_sides hS (sim hp hq) (sim (sym _ _ hp) (sym _ _ hq))

private theorem pc {p p' q q' : ccs} (hp : p ~ p') (hq : q ~ q') : p ∥ q ~ p' ∥ q' :=
  ctx_para_t (gfp_chain _) hp hq

private theorem bc {p p' q : ccs} (hp : p ~ p') : parabang p q ~ parabang p' q :=
  ctx_parabang_t (gfp_chain _) hp (sbisim_refl q)

/-- Replace a symbolic target by a bisimilar one when composing transition rules. -/
private theorem Arrives.toTarget {p r s : ccs} {l} (h : Arrives l p r) (he : r ~ s) :
    Arrives l p s := by
  obtain ⟨t, ht, htr⟩ := h
  exact ⟨t, ht, sbisim_trans htr he⟩

private theorem Arrives.parR {p q r : ccs} {l} (h : Arrives l q r) :
    Arrives l (p ∥ q) (p ∥ r) := by
  obtain ⟨t, ht, he⟩ := h
  exact Arrives.toTarget (trans_paraR ht) (pc (sbisim_refl p) he)

private theorem Arrives.parSync {p p' q q' : ccs} {a b} (hq : Arrives (comm b) q q')
    (hp : trans (comm a) p p') (hop : are_opposite a b) : Arrives .tau (p ∥ q) (p' ∥ q') := by
  obtain ⟨t, ht, he⟩ := hq
  exact Arrives.toTarget (trans_paraSynch hp ht hop) (pc (sbisim_refl _) he)

private theorem Arrives.pbL {p p' q : ccs} {l} (h : Arrives l p p') :
    Arrives l (parabang p q) (parabang p' q) := by
  obtain ⟨t, ht, he⟩ := h
  exact Arrives.toTarget (trans_parabangL ht) (bc he)

private theorem Arrives.pbSync {p p' q q' : ccs} {a b} (hp : Arrives (comm a) p p')
    (hq : trans (comm b) q q') (hop : are_opposite a b) :
    Arrives .tau (parabang p q) (parabang (p' ∥ q') q) := by
  obtain ⟨t, ht, he⟩ := hp
  exact Arrives.toTarget (trans_parabangSL hop ht hq) (bc (pc he (sbisim_refl _)))

private theorem regroup (p q r : ccs) : (p ∥ q) ∥ r ~ p ∥ (q ∥ r) := sbisim_symm (paraA p q r)

private theorem regroup_res {t p q : ccs} (h : t ~ p ∥ q) (r : ccs) :
    t ∥ r ~ p ∥ (q ∥ r) := sbisim_trans (pc h (sbisim_refl r)) (regroup _ _ _)

theorem para_parabang (p q r : ccs) : parabang (p ∥ q) r ~ p ∥ parabang q r := by
  revert p q r
  coinduction R hR ih
  intro p q z
  apply two_sides hR
  · intro l s h
    rcases trans_parabang_inv h with ⟨t, ht, he⟩ | ⟨v, hv, he⟩ |
      ⟨a, b, t, v, ht, hv, hop, rfl, he⟩ | ⟨a, b, u, v, hu, hv, hop, rfl, he⟩
    · rcases trans_para_inv ht with ⟨u, hu, et⟩ | ⟨v, hv, et⟩ |
        ⟨u, v, a, b, hu, hv, hop, rfl, et⟩
      · exact answer hR (trans_paraL hu) (sbisim_trans he (bc et)) (ih u q z)
      · exact answer hR (Arrives.parR (trans_parabangL hv)) (sbisim_trans he (bc et)) (ih p v z)
      · exact answer hR (Arrives.parSync (trans_parabangL hv) hu hop)
          (sbisim_trans he (bc et)) (ih u v z)
    · exact answer hR (Arrives.parR (trans_parabangR hv))
        (sbisim_trans he (bc (regroup p q v))) (ih p (q ∥ v) z)
    · rcases trans_para_inv ht with ⟨u, hu, et⟩ | ⟨u, hu, et⟩ | ⟨_, _, _, _, _, _, _, bad, _⟩
      · exact answer hR (Arrives.parSync (trans_parabangR hv) hu hop)
          (sbisim_trans he (bc (regroup_res et v))) (ih u (q ∥ v) z)
      · exact answer hR (Arrives.parR (trans_parabangSL hop hu hv))
          (sbisim_trans he (bc (regroup_res et v))) (ih p (u ∥ v) z)
      · cases bad
    · exact answer hR (Arrives.parR (trans_parabangSR hop hu hv))
        (sbisim_trans he (bc (regroup p q (u ∥ v)))) (ih p (q ∥ (u ∥ v)) z)
  · intro l s h
    have back (x y : ccs) := sb_chain_symm (fun _ _ h ↦ h.symm) hR _ _ (ih x y z)
    rcases trans_para_inv h with ⟨u, hu, he⟩ | ⟨t, ht, he⟩ |
      ⟨u, t, a, b, hu, ht, hop, rfl, he⟩
    · exact answer hR (Arrives.pbL (trans_paraL hu)) he (back u q)
    · rcases trans_parabang_inv ht with ⟨v, hv, et⟩ | ⟨v, hv, et⟩ |
        ⟨a, b, u, v, hu, hv, hop, rfl, et⟩ | ⟨a, b, u, v, hu, hv, hop, rfl, et⟩
      · exact answer hR (Arrives.pbL (trans_paraR hv))
          (sbisim_trans he (pc (sbisim_refl _) et)) (back p v)
      · exact answer hR (Arrives.toTarget (trans_parabangR hv) (bc (regroup p q v)))
          (sbisim_trans he (pc (sbisim_refl _) et)) (back p (q ∥ v))
      · exact answer hR (Arrives.toTarget (Arrives.pbSync (trans_paraR hu) hv hop)
          (bc (regroup p u v))) (sbisim_trans he (pc (sbisim_refl _) et)) (back p (u ∥ v))
      · exact answer hR (Arrives.toTarget (trans_parabangSR hop hu hv) (bc (regroup p q (u ∥ v))))
          (sbisim_trans he (pc (sbisim_refl _) et)) (back p (q ∥ (u ∥ v)))
    · rcases trans_parabang_inv ht with ⟨v, hv, et⟩ | ⟨v, hv, et⟩ |
        ⟨_, _, _, _, _, _, _, bad, _⟩ | ⟨_, _, _, _, _, _, _, bad, _⟩
      · exact answer hR (Arrives.pbL (trans_paraSynch hu hv hop))
          (sbisim_trans he (pc (sbisim_refl _) et)) (back u v)
      · exact answer hR (Arrives.toTarget (Arrives.pbSync (trans_paraL hu) hv hop)
          (bc (regroup u q v))) (sbisim_trans he (pc (sbisim_refl _) et)) (back u (q ∥ v))
      · cases bad
      · cases bad

private theorem swap_tail (p q r : ccs) : (p ∥ q) ∥ r ~ (p ∥ r) ∥ q :=
  sbisim_trans (regroup p q r) (sbisim_trans (pc (sbisim_refl p) (paraC q r)) (paraA p r q))

theorem parabang_aux (p q : ccs) : parabang (p ∥ q) q ~ parabang p q := by
  revert p q
  coinduction R hR ih
  intro p q
  have same := sb_chain_refl (fun _ ↦ rfl) hR
  apply two_sides hR
  · intro l s h
    rcases trans_parabang_inv h with ⟨t, ht, he⟩ | ⟨v, hv, he⟩ |
      ⟨a, b, t, v, ht, hv, hop, rfl, he⟩ | ⟨a, b, u, v, hu, hv, hop, rfl, he⟩
    · rcases trans_para_inv ht with ⟨u, hu, et⟩ | ⟨v, hv, et⟩ |
        ⟨u, v, a, b, hu, hv, hop, rfl, et⟩
      · exact answer hR (trans_parabangL hu) (sbisim_trans he (bc et)) (ih u q)
      · exact answer hR (trans_parabangR hv) (sbisim_trans he (bc et)) (same _)
      · exact answer hR (trans_parabangSL hop hu hv) (sbisim_trans he (bc et)) (same _)
    · exact answer hR (trans_parabangR hv) (sbisim_trans he (bc (swap_tail p q v))) (ih (p ∥ v) q)
    · rcases trans_para_inv ht with ⟨u, hu, et⟩ | ⟨u, hu, et⟩ | ⟨_, _, _, _, _, _, _, bad, _⟩
      · exact answer hR (trans_parabangSL hop hu hv)
          (sbisim_trans he (bc (sbisim_trans (pc et (sbisim_refl v)) (swap_tail u q v))))
          (ih (u ∥ v) q)
      · exact answer hR (trans_parabangSR hop hu hv) (sbisim_trans he (bc (regroup_res et v)))
          (same _)
      · cases bad
    · exact answer hR (trans_parabangSR hop hu hv) (sbisim_trans he (bc (swap_tail p q (u ∥ v))))
        (ih (p ∥ (u ∥ v)) q)
  · intro l s h
    rcases trans_parabang_inv h with ⟨u, hu, he⟩ | ⟨v, hv, he⟩ |
      ⟨a, b, u, v, hu, hv, hop, rfl, he⟩ | ⟨a, b, u, v, hu, hv, hop, rfl, he⟩
    · exact answer hR (Arrives.pbL (trans_paraL hu)) he
        (sb_chain_symm (fun _ _ h ↦ h.symm) hR _ _ (ih u q))
    · exact answer hR (Arrives.pbL (trans_paraR hv)) he (same _)
    · exact answer hR (Arrives.pbL (trans_paraSynch hu hv hop)) he (same _)
    · exact answer hR (Arrives.toTarget (Arrives.pbSync (trans_paraR hu) hv hop)
        (bc (regroup p u v))) he (same _)

theorem parabang_eq (p q : ccs) : parabang p q ~ p ∥ bang q :=
  sbisim_trans (sbisim_symm (parabang_aux p q)) (para_parabang p q q)

theorem unfold_bang' (p : ccs) : bang p ~ bang p ∥ p :=
  sbisim_trans (parabang_eq p p) (paraC p (bang p))

def model : term → ccs
  | .DoneT => nil
  | .ActionT a p => «prefix» a (model p)
  | .TauT p => .step (model p)
  | .ParaT p q => para (model p) (model q)
  | .PlusT p q => plus (model p) (model q)
  | .RestrictT c p => new c (model p)
  | .rep p => bang (model p)

namespace DenNotations
scoped notation "⟦" t "⟧" => model t
end DenNotations

end Examples.CCS
