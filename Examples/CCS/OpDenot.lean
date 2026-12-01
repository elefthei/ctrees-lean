/- SPDX-License-Identifier: MIT -/
module

public import Examples.CCS.Denotation
public import Examples.CCS.Operational

/-! Correspondence of operational and tree bisimilarity (← CCS/OpDenot.v). -/

@[expose] public section
namespace Examples.CCS
open CTree FixedPoint Operational

theorem SRep' (h : step a P P') : step a (.rep P) (.ParaT P' (.rep P)) := .SRep (.SParL h)

theorem trans_nil_inv {r : ccs} : ¬ trans l nil r := trans_stuck_inv

def ι : Option action → Label.{0,0} ActionE
  | none => .tau
  | some a => comm a

def γ : Label.{0,0} ActionE → Option action
  | .obs a _ => some a
  | _ => none

theorem are_opposite_op (a : action) : are_opposite a (op a) := by
  cases a <;> simp [are_opposite, op, eqb_action]

theorem are_opposite_are_op {a b : action} (h : are_opposite a b) : a = op b := by
  cases a <;> cases b <;> simp_all [are_opposite, eqb_action, op]

private theorem opposite_right {a b : action} (h : are_opposite a b) : b = op a := by
  rw [are_opposite_are_op h]; cases b <;> rfl

theorem use_channel_can_comm (c : chan) (a : Option action) :
    use_channel c a = false ↔ can_comm c (ι a) = true := by
  cases a with
  | none => simp [use_channel, can_comm, ι]
  | some a => cases a <;> simp [use_channel, can_comm, ι, comm]

theorem ιγ {l : Label ActionE} {t u : ccs} (h : trans l t u) : ι (γ l) = l := by
  cases l with
  | tau => rfl
  | obs a x => cases x; rfl
  | @val Y y => cases trans_val_invT h; exact PEmpty.elim y

theorem γι (a : Option action) : γ (ι a) = a := by cases a <;> rfl

def forward (R : Rel term ccs) : Prop :=
  ∀ P P' q a, R P q → step a P P' → ∃ q', trans (ι a) q q' ∧ R P' q'

def backward (R : Rel term ccs) : Prop :=
  ∀ P q q' l, R P q → trans l q q' → ∃ P', step (γ l) P P' ∧ R P' q'

def bisim (R : Rel term ccs) : Prop := forward R ∧ backward R

def bisimilar (P : term) (q : ccs) : Prop := ∃ R, bisim R ∧ R P q

theorem bisimilar_bisim : bisim bisimilar := by
  constructor
  · rintro P P' q a ⟨R, hR, h⟩ hs
    obtain ⟨q', hq, h'⟩ := hR.1 _ _ _ _ h hs
    exact ⟨q', hq, R, hR, h'⟩
  · rintro P q q' l ⟨R, hR, h⟩ hq
    obtain ⟨P', hs, h'⟩ := hR.2 _ _ _ _ h hq
    exact ⟨P', hs, R, hR, h'⟩

def bisim_model (P : term) (q : ccs) : Prop := model P ~ q

private theorem para_congr {p p' q q' : ccs} (hp : p ~ p') (hq : q ~ q') :
    para p q ~ para p' q' := ctx_para_t (gfp_chain _) hp hq

private theorem new_congr (c : chan) {p p' : ccs} (h : p ~ p') : new c p ~ new c p' :=
  ctx_new_st c (gfp_chain _) h

private theorem match_trans {p q p' : ccs} (h : p ~ q) (ht : trans l p p') :
    ∃ q', trans l q q' ∧ p' ~ q' := by
  obtain ⟨_, q', hq, h', rfl⟩ := (sbisim_unfold.1 h).1 _ _ ht
  exact ⟨q', hq, h'⟩

private theorem model_step {a P P'} (h : step a P P') :
    ∃ q, trans (ι a) (model P) q ∧ q ~ model P' := by
  induction h with
  | SAct => exact ⟨_, trans_prefix _ _, sbisim_refl _⟩
  | STau => exact ⟨_, trans_step _, sbisim_refl _⟩
  | SSumL _ ih =>
    obtain ⟨q, hq, he⟩ := ih
    exact ⟨q, trans_plusL hq, he⟩
  | SSumR _ ih =>
    obtain ⟨q, hq, he⟩ := ih
    exact ⟨q, trans_plusR hq, he⟩
  | SParL _ ih =>
    obtain ⟨q, hq, he⟩ := ih
    obtain ⟨r, hr, h'⟩ := trans_paraL (q := model _) hq
    exact ⟨r, hr, sbisim_trans h' (para_congr he (sbisim_refl _))⟩
  | SParR _ ih =>
    obtain ⟨q, hq, he⟩ := ih
    obtain ⟨r, hr, h'⟩ := trans_paraR (p := model _) hq
    exact ⟨r, hr, sbisim_trans h' (para_congr (sbisim_refl _) he)⟩
  | SPar _ _ ihp ihq =>
    obtain ⟨p, hp, ep⟩ := ihp
    obtain ⟨q, hq, eq⟩ := ihq
    obtain ⟨r, hr, h'⟩ := trans_paraSynch hp hq (are_opposite_op _)
    exact ⟨r, hr, sbisim_trans h' (para_congr ep eq)⟩
  | SRes _ hc ih =>
    obtain ⟨q, hq, he⟩ := ih
    obtain ⟨r, hr, h'⟩ := trans_new hq ((use_channel_can_comm _ _).1 hc)
    exact ⟨r, hr, sbisim_trans h' (new_congr _ he)⟩
  | SRep _ ih =>
    obtain ⟨q, hq, he⟩ := ih
    obtain ⟨r, hr, h'⟩ := match_trans (sbisim_trans (paraC _ _) (sbisim_symm (unfold_bang' _))) hq
    exact ⟨r, hr, sbisim_trans (sbisim_symm h') he⟩

theorem complete : forward bisim_model := by
  intro P P' q a h hs
  obtain ⟨r, hr, he⟩ := model_step hs
  obtain ⟨q', hq, he'⟩ := match_trans h hr
  exact ⟨q', hq, sbisim_trans (sbisim_symm he) he'⟩

/-- A fresh copy of the replicated process can be absorbed into the replicated tail. -/
private theorem absorb_copy (p x : ccs) : parabang (para p x) p ~ parabang x p :=
  sbisim_trans (ctx_parabang_t (gfp_chain _) (paraC p x) (sbisim_refl p)) (parabang_aux x p)

/-- With identical copies, the four replication rules reduce to a solo act or a synchronisation. -/
private theorem bang_trans_inv {p r : ccs} (h : trans l (bang p) r) :
    (∃ x, trans l p x ∧ r ~ parabang x p) ∨
    (∃ a b x y, trans (comm a) p x ∧ trans (comm b) p y ∧ are_opposite a b ∧
      l = .tau ∧ r ~ parabang (para x y) p) := by
  rcases trans_parabang_inv h with h | ⟨x, hx, hr⟩ | h | ⟨a, b, x, y, hx, hy, ho, hl, hr⟩
  · exact .inl h
  · exact .inl ⟨x, hx, sbisim_trans hr (absorb_copy _ _)⟩
  · exact .inr h
  · exact .inr ⟨a, b, x, y, hx, hy, ho, hl, sbisim_trans hr (absorb_copy _ _)⟩

private theorem step_model (P : term) {r : ccs} {l} (ht : trans l (model P) r) :
    ∃ P', step (γ l) P P' ∧ r ~ model P' := by
  induction P generalizing r l with
  | DoneT => exact (trans_nil_inv ht).elim
  | TauT _ _ =>
    obtain ⟨rfl, rfl⟩ := trans_step_inv ht
    exact ⟨_, .STau, sbisim_refl _⟩
  | ActionT a P _ =>
    obtain ⟨rfl, rfl⟩ := trans_prefix_inv ht
    exact ⟨_, .SAct, sbisim_refl _⟩
  | ParaT P Q ihp ihq =>
    rcases trans_para_inv ht with ⟨x, hx, hr⟩ | ⟨y, hy, hr⟩ | ⟨x, y, a, b, hx, hy, ho, rfl, hr⟩
    · obtain ⟨P', hs, he⟩ := ihp hx
      exact ⟨_, .SParL hs, sbisim_trans hr (para_congr he (sbisim_refl _))⟩
    · obtain ⟨Q', hs, he⟩ := ihq hy
      exact ⟨_, .SParR hs, sbisim_trans hr (para_congr (sbisim_refl _) he)⟩
    · obtain ⟨P', hp, ep⟩ := ihp hx
      obtain ⟨Q', hq, eq⟩ := ihq hy
      obtain rfl := opposite_right ho
      exact ⟨_, .SPar hp hq, sbisim_trans hr (para_congr ep eq)⟩
  | PlusT P Q ihp ihq =>
    rcases trans_plus_inv ht with ⟨_, hx, rfl⟩ | ⟨_, hy, rfl⟩
    · obtain ⟨P', hs, he⟩ := ihp hx
      exact ⟨P', .SSumL hs, he⟩
    · obtain ⟨Q', hs, he⟩ := ihq hy
      exact ⟨Q', .SSumR hs, he⟩
  | RestrictT c P ih =>
    obtain ⟨x, hc, hx, hr⟩ := trans_new_inv ht
    obtain ⟨P', hs, he⟩ := ih hx
    refine ⟨_, .SRes hs ((use_channel_can_comm _ _).2 ?_), sbisim_trans hr (new_congr c he)⟩
    rwa [ιγ hx]
  | rep P ih =>
    rcases bang_trans_inv ht with ⟨x, hx, hr⟩ | ⟨a, b, x, y, hx, hy, ho, rfl, hr⟩
    · obtain ⟨P', hs, he⟩ := ih hx
      exact ⟨_, SRep' hs, sbisim_trans hr (sbisim_trans (parabang_eq _ _)
        (para_congr he (sbisim_refl _)))⟩
    · obtain ⟨P', hp, ep⟩ := ih hx
      obtain ⟨Q', hq, eq⟩ := ih hy
      obtain rfl := opposite_right ho
      refine ⟨_, .SRep (.SPar hp (SRep' hq)), sbisim_trans hr ?_⟩
      exact sbisim_trans (para_parabang _ _ _)
        (para_congr ep (sbisim_trans (parabang_eq _ _) (para_congr eq (sbisim_refl _))))

theorem correct : backward bisim_model := by
  intro P q q' l h hq
  obtain ⟨r, hr, he⟩ := match_trans (sbisim_symm h) hq
  obtain ⟨P', hs, he'⟩ := step_model P hr
  exact ⟨P', hs, sbisim_symm (sbisim_trans he he')⟩

theorem term_model_bisimilar (P : term) : bisimilar P (model P) :=
  ⟨bisim_model, ⟨complete, correct⟩, sbisim_refl _⟩

def forward_inv (R : Rel ccs term) : Prop :=
  ∀ p p' Q l, R p Q → trans l p p' → ∃ Q', step (γ l) Q Q' ∧ R p' Q'

def backward_inv (R : Rel ccs term) : Prop :=
  ∀ p Q Q' a, R p Q → step a Q Q' → ∃ p', trans (ι a) p p' ∧ R p' Q'

def bisim_inv (R : Rel ccs term) : Prop := forward_inv R ∧ backward_inv R

def bisimilar_inv (p : ccs) (Q : term) : Prop := ∃ R, bisim_inv R ∧ R p Q

def rev {α β : Type*} (R : Rel α β) : Rel β α := flip R

theorem bisim_bisim_inv {R} (h : bisim R) : bisim_inv (rev R) :=
  ⟨fun _ _ _ _ => h.2 _ _ _ _, fun _ _ _ _ => h.1 _ _ _ _⟩

theorem bisimilar_bisimilar_inv {p P} : bisimilar_inv p P → bisimilar P p := by
  rintro ⟨R, h, hR⟩
  exact ⟨rev R, ⟨fun _ _ _ _ => h.2 _ _ _ _, fun _ _ _ _ => h.1 _ _ _ _⟩, hR⟩

private theorem bisimilar_to_inv {P p} : bisimilar P p → bisimilar_inv p P := by
  rintro ⟨R, h, hR⟩
  exact ⟨rev R, bisim_bisim_inv h, hR⟩

theorem bisimilar_inv_bisim_inv : bisim_inv bisimilar_inv := by
  constructor
  · intro p p' Q l h ht
    obtain ⟨Q', hs, h'⟩ := bisimilar_bisim.2 _ _ _ _ (bisimilar_bisimilar_inv h) ht
    exact ⟨Q', hs, bisimilar_to_inv h'⟩
  · intro p Q Q' a h hs
    obtain ⟨p', ht, h'⟩ := bisimilar_bisim.1 _ _ _ _ (bisimilar_bisimilar_inv h) hs
    exact ⟨p', ht, bisimilar_to_inv h'⟩

theorem term_model_bisimilar_inv (P : term) : bisimilar_inv (model P) P :=
  bisimilar_to_inv (term_model_bisimilar P)

theorem cross_model_compose {T t u U} : bisimilar t T → Operational.bisim t u →
    bisimilar u U → T ~ U := by
  revert T t u U
  coinduction R _ ih
  intro T t u U ht h hu
  have hop := gfp_pfp (b := Operational.b) _ _ h
  constructor
  · intro l T' hT
    obtain ⟨t', hs, ht'⟩ := bisimilar_bisim.2 _ _ _ _ ht hT
    obtain ⟨u', hs', h'⟩ := hop.1 _ _ hs
    obtain ⟨U', hU, hu'⟩ := bisimilar_bisim.1 _ _ _ _ hu hs'
    exact ⟨_, U', hU, ih ht' h' hu', (ιγ hT).symm⟩
  · intro l U' hU
    obtain ⟨u', hs, hu'⟩ := bisimilar_bisim.2 _ _ _ _ hu hU
    obtain ⟨t', hs', h'⟩ := hop.2 _ _ hs
    obtain ⟨T', hT, ht'⟩ := bisimilar_bisim.1 _ _ _ _ ht hs'
    exact ⟨_, T', hT, ih ht' h' hu', ιγ hU⟩

theorem cross_model_compose' {T t u U} : bisimilar t T → T ~ U →
    bisimilar u U → Operational.bisim t u := by
  revert T t u U
  coinduction R _ ih
  intro T t u U ht h hu
  constructor
  · intro a t' hs
    obtain ⟨T', hT, ht'⟩ := bisimilar_bisim.1 _ _ _ _ ht hs
    obtain ⟨U', hU, h'⟩ := match_trans h hT
    obtain ⟨u', hs', hu'⟩ := bisimilar_bisim.2 _ _ _ _ hu hU
    exact ⟨u', γι a ▸ hs', ih ht' h' hu'⟩
  · intro a u' hs
    obtain ⟨U', hU, hu'⟩ := bisimilar_bisim.1 _ _ _ _ hu hs
    obtain ⟨T', hT, h'⟩ := match_trans (sbisim_symm h) hU
    obtain ⟨t', hs', ht'⟩ := bisimilar_bisim.2 _ _ _ _ ht hT
    exact ⟨t', γι a ▸ hs', ih ht' (sbisim_symm h') hu'⟩

theorem embed_sound {t u} : Operational.bisim t u → model t ~ model u :=
  fun h ↦ cross_model_compose (term_model_bisimilar _) h (term_model_bisimilar _)

theorem embed_complete {t u} : model t ~ model u → Operational.bisim t u :=
  fun h ↦ cross_model_compose' (term_model_bisimilar _) h (term_model_bisimilar _)

theorem equiv_bisims {t u} : model t ~ model u ↔ Operational.bisim t u :=
  ⟨embed_complete, embed_sound⟩

end Examples.CCS
