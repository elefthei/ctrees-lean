/- SPDX-License-Identifier: MIT -/
module

public import Logic.Interp.State
public import Logic.Events.Heap
public import Logic.Events.Writer
public import Logic.Sep.HeapModel
public import Logic.CTree.Core

/-!
# Checked heap accesses, malloc and whole-block free

One handler for `heapE`, polymorphic in its output effect `F`, branch signature `B` and an
untouched auxiliary state; the managed memory (`ManagedHeap`) is the first state component.
Allocation rejects size 0 and searches from address 1 for the first free block with silent guards;
missing reads/writes/CAS are stuck, a failed CAS leaves the state unchanged, and free is exactly
`managed_free` (← `CTree/Interp/Heap.v`). Lean's `StateT` returns `(value, state)`.
-/

@[expose] public section
namespace Tisl
open CTree CTree.FixedPoint Tisl.Heap Tisl.Pcm
open Event (Effect h_sum)

/-- Extensional equality of managed heaps from pointwise equivalence. -/
theorem managed_heap_ext (m m' : ManagedHeap) : m ≈ m' → m = m' := by
  obtain ⟨h, al⟩ := m; obtain ⟨h', al'⟩ := m'
  rintro ⟨Hh, Hal⟩
  exact Prod.ext (funext Hh) (funext Hal)

/-- First-fit search on an immutable snapshot: every rejected candidate is a silent guard; only
success changes the heap. Returns `(base, (heap', aux))`. -/
def alloc_search {F B : Effect.{0}} {Sig : Type} (h : Heap) (size candidate : Nat) (aux : Sig) :
    CTree.{0,0} F B (Nat × (Heap × Sig)) :=
  match size with
  | 0 => .stuck
  | _ + 1 => .iter candidate fun c =>
    if block_freeb h c size then pure (.inr (c, (hunion (hblock c size) h, aux)))
    else pure (.inl (c + 1))

/-- The checked heap handler. The state is `((h, allocs), aux)`: data heap, live extents and
auxiliary state. Allocation reuses the searched heap and records the extent. -/
def heap_handler {F B : Effect.{0}} {Sig : Type} :
    (e : heapE.I) → StateT (ManagedHeap × Sig) (CTree.{0,0} F B) (heapE.O e)
  | .read a => fun s =>
    match s.1.1 a with
    | some v => pure (v, s)
    | none => .stuck
  | .write a v => fun s =>
    match s.1.1 a with
    | some _ => pure (⟨⟩, ((upd s.1.1 a v, s.1.2), s.2))
    | none => .stuck
  | .alloc size => fun s =>
    alloc_search s.1.1 size 1 s.2 >>= fun r =>
      pure (r.1, ((r.2.1, upd s.1.2 r.1 size), r.2.2))
  | .free base => fun s =>
    match managed_free s.1 base with
    | some memory' => pure (⟨⟩, (memory', s.2))
    | none => .stuck
  | .cas a expected desired => fun s =>
    match s.1.1 a with
    | none => .stuck
    | some current =>
      if current = expected then pure (true, ((upd s.1.1 a desired, s.1.2), s.2))
      else pure (false, s)

/-- Observe successful mutations only (write, allocation, successful CAS, nonzero free). -/
def heap_mutation_obs {Sig : Type} :
    (e : heapE.I) → heapE.O e → ManagedHeap × Sig → Option ManagedHeap
  | .write .., _, post => some post.1
  | .alloc _, _, post => some post.1
  | .cas .., success, post => match (success : Bool) with
    | true => some post.1
    | false => none
  | .free base, _, post => match base with
    | 0 => none
    | _ + 1 => some post.1
  | .read _, _, _ => none

/-- The instrumented heap handler: logs a snapshot of the memory after each successful mutation. -/
def heap_handlerW {W : Type} {B : Effect.{0}} {Sig : Type} (snapshot : ManagedHeap → W) :
    (e : heapE.I) → StateT (ManagedHeap × Sig) (ctreeW.{0,0} W B) (heapE.O e) :=
  h_instr (heap_handler (F := void1)) fun e r post => (heap_mutation_obs e r post).map snapshot

/-! ## Raw handler equations -/

section HandlerEquations
variable {F B : Effect.{0}} {Sig : Type}

theorem heap_handler_rd_some (a : Nat) (h allocs : Heap) (aux : Sig) (v : Nat) :
    h a = some v →
    heap_handler (F := F) (B := B) (.read a) ((h, allocs), aux) = pure (v, ((h, allocs), aux)) :=
  fun H => by simp [heap_handler, H]

theorem heap_handler_rd_none (a : Nat) (h allocs : Heap) (aux : Sig) :
    h a = none → heap_handler (F := F) (B := B) (.read a) ((h, allocs), aux) = .stuck :=
  fun H => by simp [heap_handler, H]

theorem heap_handler_wr_some (a : Nat) (h allocs : Heap) (aux : Sig) (v w : Nat) :
    h a = some w →
    heap_handler (F := F) (B := B) (.write a v) ((h, allocs), aux) =
      pure (⟨⟩, ((upd h a v, allocs), aux)) :=
  fun H => by simp [heap_handler, H]

theorem heap_handler_wr_none (a : Nat) (h allocs : Heap) (aux : Sig) (v : Nat) :
    h a = none → heap_handler (F := F) (B := B) (.write a v) ((h, allocs), aux) = .stuck :=
  fun H => by simp [heap_handler, H]

theorem heap_handler_cas_success (a expected desired : Nat) (h allocs : Heap) (aux : Sig) :
    h a = some expected →
    heap_handler (F := F) (B := B) (.cas a expected desired) ((h, allocs), aux) =
      pure (true, ((upd h a desired, allocs), aux)) :=
  fun H => by simp [heap_handler, H]

theorem heap_handler_cas_failure (a expected desired current : Nat) (h allocs : Heap) (aux : Sig) :
    h a = some current → current ≠ expected →
    heap_handler (F := F) (B := B) (.cas a expected desired) ((h, allocs), aux) =
      pure (false, ((h, allocs), aux)) :=
  fun H N => by simp [heap_handler, H, N]

theorem heap_handler_cas_missing (a expected desired : Nat) (h allocs : Heap) (aux : Sig) :
    h a = none →
    heap_handler (F := F) (B := B) (.cas a expected desired) ((h, allocs), aux) = .stuck :=
  fun H => by simp [heap_handler, H]

/-- A successful free releases exactly the recorded block. -/
theorem heap_handler_free (base : Nat) (memory memory' : ManagedHeap) (aux : Sig) :
    managed_free memory base = some memory' →
    heap_handler (F := F) (B := B) (.free base) (memory, aux) = pure (⟨⟩, (memory', aux)) :=
  fun H => by simp [heap_handler, H]

/-- Interior-pointer, unknown-base and double frees are faults. -/
theorem heap_handler_free_invalid (base : Nat) (memory : ManagedHeap) (aux : Sig) :
    managed_free memory base = none →
    heap_handler (F := F) (B := B) (.free base) (memory, aux) = .stuck :=
  fun H => by simp [heap_handler, H]

end HandlerEquations

/-! ## Allocation search -/

section AllocSearch
variable {F B : Effect.{0}} {Sig : Type}

theorem unfold_alloc_search (h : Heap) (size candidate : Nat) (aux : Sig) :
    (alloc_search (F := F) (B := B) h size candidate aux).head =
      match size with
      | 0 => .stuck
      | _ + 1 =>
        if block_freeb h candidate size
        then .ret (candidate, (hunion (hblock candidate size) h, aux))
        else .guard (alloc_search h size (candidate + 1) aux) := by
  cases size with
  | zero => rfl
  | succ n =>
    rw [alloc_search, head_iter]
    split <;> rfl

/-- The search from `start` is exactly `base - start` guards before the first fit `base`. -/
theorem alloc_search_guards (h : Heap) (size start base : Nat) (aux : Sig) :
    0 < size → start ≤ base → block_free h base size →
    (∀ j, start ≤ j → j < base → ¬ block_free h j size) →
    GuardPrefix (base - start) (alloc_search (F := F) (B := B) h size start aux)
      (pure (base, (hunion (hblock base size) h, aux))) := by
  intro Pos L Free First
  obtain ⟨size, rfl⟩ : ∃ n, size = n + 1 := ⟨size - 1, by omega⟩
  generalize D : base - start = distance
  induction distance generalizing start with
  | zero =>
    obtain rfl : start = base := by omega
    apply GuardPrefix.of_head
    simp [unfold_alloc_search, (block_freeb_spec _ _ _).2 Free]
  | succ distance ih =>
    have Test : block_freeb h start (size + 1) = false := by
      cases T : block_freeb h start (size + 1)
      · rfl
      · exact absurd ((block_freeb_spec _ _ _).1 T) (First start (Nat.le_refl _) (by omega))
    apply GuardPrefix.cons (u := alloc_search h (size + 1) (start + 1) aux)
    · simp [unfold_alloc_search, Test]
    · exact ih (start + 1) (by omega) (fun j J B' => First j (by omega) B') (by omega)

theorem alloc_search_first (h : Heap) (size start base : Nat) (aux : Sig) :
    0 < size → start ≤ base → block_free h base size →
    (∀ j, start ≤ j → j < base → ¬ block_free h j size) →
    alloc_search (F := F) (B := B) h size start aux ~
      (pure (base, (hunion (hblock base size) h, aux)) : CTree.{0,0} F B _) := by
  intro Pos L Free First
  exact (alloc_search_guards h size start base aux Pos L Free First).sbisim

/-- With no suitable block, every finite guard path still exposes the next search guard. -/
theorem alloc_search_no_space_guards (h : Heap) (size start : Nat) (aux : Sig) :
    0 < size → (∀ j, start ≤ j → ¬ block_free h j size) →
    GuardDiverges (alloc_search (F := F) (B := B) h size start aux) := by
  intro Pos Full
  obtain ⟨size, rfl⟩ : ∃ n, size = n + 1 := ⟨size - 1, by omega⟩
  have next (c : Nat) (hn : ¬ block_free h c (size + 1)) :
      (alloc_search (F := F) (B := B) h (size + 1) c aux).head =
        .guard (alloc_search h (size + 1) (c + 1) aux) := by
    simp [unfold_alloc_search, show ¬ block_freeb h c (size + 1) = true from
      fun hb => hn ((block_freeb_spec _ _ _).1 hb)]
  apply GuardDiverges.iff_head.mpr
  intro n z path
  induction n generalizing start with
  | zero =>
    obtain rfl := GuardPath.zero_iff.mp path
    exact ⟨_, next start (Full start (Nat.le_refl _))⟩
  | succ n ih =>
    obtain ⟨q, hq, path⟩ := GuardPath.succ_iff.mp path
    obtain rfl := CTreeF.guard.inj (hq.symm.trans (next start (Full start (Nat.le_refl _))))
    exact ih (start + 1) (fun j J => Full j (by omega)) path

theorem alloc_search_no_space (h : Heap) (size start : Nat) (aux : Sig) :
    0 < size → (∀ j, start ≤ j → ¬ block_free h j size) →
    alloc_search (F := F) (B := B) h size start aux ~ (CTree.spin : CTree F B (Nat × Heap × Sig)) := by
  intro Pos Full
  exact (alloc_search_no_space_guards h size start aux Pos Full).sbisim_spin

theorem heap_handler_alloc_zero (h allocs : Heap) (aux : Sig) :
    heap_handler (F := F) (B := B) (.alloc 0) ((h, allocs), aux) = .stuck := by
  rfl

/-- First-fit allocation in raw form: exactly `base - 1` leading guards. -/
theorem heap_handler_alloc_first_guards (h allocs : Heap) (size base : Nat) (aux : Sig) :
    0 < size → 0 < base → block_free h base size →
    (∀ j, 0 < j → j < base → ¬ block_free h j size) →
    GuardPrefix (base - 1) (heap_handler (F := F) (B := B) (.alloc size) ((h, allocs), aux))
      (pure (base, (managed_alloc (h, allocs) base size, aux))) := by
  intro Pos B' Free First
  exact (alloc_search_guards h size 1 base aux Pos B' Free First).bind _

/-- Malloc returns the first-fit base and records its extent. -/
theorem heap_handler_alloc_first (h allocs : Heap) (size base : Nat) (aux : Sig) :
    0 < size → 0 < base → block_free h base size →
    (∀ j, 0 < j → j < base → ¬ block_free h j size) →
    heap_handler (F := F) (B := B) (.alloc size) ((h, allocs), aux) ~
      (pure (base, (managed_alloc (h, allocs) base size, aux)) : CTree.{0,0} F B _) := by
  intro Pos B' Free First
  exact (heap_handler_alloc_first_guards h allocs size base aux Pos B' Free First).sbisim

/-- A finite heap always admits a first-fit witness. -/
theorem heap_handler_alloc_finite (h allocs : Heap) (size : Nat) (aux : Sig) :
    heap_finite h → 0 < size →
    ∃ base, 0 < base ∧ block_free h base size ∧
      (∀ j, 0 < j → j < base → ¬ block_free h j size) ∧
      heap_handler (F := F) (B := B) (.alloc size) ((h, allocs), aux) ~
        (pure (base, (managed_alloc (h, allocs) base size, aux)) : CTree.{0,0} F B _) := by
  rintro ⟨B', Bound⟩ Pos
  have Search : ∀ distance start, max 1 B' = start + distance →
      ∃ base, start ≤ base ∧ block_free h base size ∧
        (∀ j, start ≤ j → j < base → ¬ block_free h j size) := by
    intro distance
    induction distance with
    | zero =>
      intro start D
      exact ⟨start, Nat.le_refl _, heap_bounded_block_free _ _ _ _ Bound (by omega),
        fun j J L => absurd L (by omega)⟩
    | succ distance ih =>
      intro start D
      cases T : block_freeb h start size
      · obtain ⟨base, L, F0, First⟩ := ih (start + 1) (by omega)
        refine ⟨base, by omega, F0, fun j J Lt Free => ?_⟩
        by_cases E : j = start
        · subst E; rw [(block_freeb_spec _ _ _).2 Free] at T; cases T
        · exact First j (by omega) Lt Free
      · exact ⟨start, Nat.le_refl _, (block_freeb_spec _ _ _).1 T,
          fun j J L => absurd L (by omega)⟩
  obtain ⟨base, L, F0, First⟩ := Search (max 1 B' - 1) 1 (by omega)
  exact ⟨base, by omega, F0, fun j J Lt => First j J Lt,
    heap_handler_alloc_first h allocs size base aux Pos (by omega) F0 fun j J Lt => First j J Lt⟩

theorem heap_handler_alloc_no_space_guards (h allocs : Heap) (size : Nat) (aux : Sig) :
    0 < size → (∀ j, 0 < j → ¬ block_free h j size) →
    GuardDiverges (heap_handler (F := F) (B := B) (.alloc size) ((h, allocs), aux)) := by
  intro Pos Full
  exact (alloc_search_no_space_guards h size 1 aux Pos Full).bind _

theorem heap_handler_alloc_no_space (h allocs : Heap) (size : Nat) (aux : Sig) :
    0 < size → (∀ j, 0 < j → ¬ block_free h j size) →
    heap_handler (F := F) (B := B) (.alloc size) ((h, allocs), aux) ~
      (CTree.spin : CTree F B (Nat × ManagedHeap × Sig)) := by
  intro Pos Full
  exact (heap_handler_alloc_no_space_guards h allocs size aux Pos Full).sbisim_spin

/-- The search followed by a continuation: `base - start` guards, then the continuation. -/
theorem alloc_search_bind_guards {X : Type} (h : Heap) (size start base : Nat) (aux : Sig)
    (k : Nat × (Heap × Sig) → CTree.{0,0} F B X) :
    0 < size → start ≤ base → block_free h base size →
    (∀ j, start ≤ j → j < base → ¬ block_free h j size) →
    GuardPrefix (base - start) (alloc_search h size start aux >>= k)
      (k (base, (hunion (hblock base size) h, aux))) := by
  intro Pos L Free First
  exact (alloc_search_guards h size start base aux Pos L Free First).bind k

end AllocSearch

/-- One heap event under `interp_state` with a summed handler: the handler answers and the
continuation resumes behind one guard. -/
private theorem interp_heap_vis' {F G B : Effect.{0}} {S X : Type}
    (hh : (e : heapE.I) → StateT S (CTree.{0,0} F B) (heapE.O e))
    (other : (e : G.I) → StateT S (CTree.{0,0} F B) (G.O e)) (e : heapE.I)
    (k : heapE.O e → CTree.{0,0} (heapE ⊕ₑ G) B X) (s : S) :
    interp_state (h_sum hh other) (CTree.vis' (E₁ := heapE) e k) s =
      hh e s >>= fun xs => .guard (interp_state (h_sum hh other) (k xs.1) xs.2) :=
  interp_state_vis (h_sum hh other) (.inl e) k s

private theorem heap_trigger_bind {G B : Effect.{0}} {X : Type} (e : heapE.I)
    (k : heapE.O e → CTree.{0,0} (heapE ⊕ₑ G) B X) :
    (CTree.trigger' heapE e >>= k) = CTree.vis' (E₁ := heapE) e k := by
  simp [CTree.trigger']

/-! ## Lifting through `interp_state`

Adding another effect handler leaves the checked memory paths unchanged; `other` is arbitrary. -/

section HeapInterp
variable {F G B : Effect.{0}} {Sig : Type}
  (other : (e : G.I) → StateT (ManagedHeap × Sig) (CTree.{0,0} F B) (G.O e))

theorem interp_heap_rd {X : Type} (a : Nat) (h allocs : Heap) (aux : Sig) (v : Nat)
    (k : Nat → CTree.{0,0} (heapE ⊕ₑ G) B X) :
    h a = some v →
    interp_state (h_sum heap_handler other) (heap_read a >>= k) ((h, allocs), aux) ~
      interp_state (h_sum heap_handler other) (k v) ((h, allocs), aux) := by
  intro H
  rw [heap_read, heap_trigger_bind, interp_heap_vis', heap_handler_rd_some a h allocs aux v H,
    pure_bind']
  exact sb_guard _

theorem interp_heap_wr {X : Type} (a : Nat) (h allocs : Heap) (aux : Sig) (v w : Nat)
    (k : PUnit → CTree.{0,0} (heapE ⊕ₑ G) B X) :
    h a = some w →
    interp_state (h_sum heap_handler other) (heap_write a v >>= k) ((h, allocs), aux) ~
      interp_state (h_sum heap_handler other) (k ⟨⟩) ((upd h a v, allocs), aux) := by
  intro H
  rw [heap_write, heap_trigger_bind, interp_heap_vis', heap_handler_wr_some a h allocs aux v w H,
    pure_bind']
  exact sb_guard _

theorem interp_heap_wr_present {X : Type} (a : Nat) (h allocs : Heap) (aux : Sig) (v : Nat)
    (k : PUnit → CTree.{0,0} (heapE ⊕ₑ G) B X) :
    h a ≠ none →
    interp_state (h_sum heap_handler other) (heap_write a v >>= k) ((h, allocs), aux) ~
      interp_state (h_sum heap_handler other) (k ⟨⟩) ((upd h a v, allocs), aux) := by
  intro H
  obtain ⟨w, Hw⟩ := Option.ne_none_iff_exists'.1 H
  exact interp_heap_wr other a h allocs aux v w k Hw

theorem interp_heap_rd_stuck (a : Nat) (h allocs : Heap) (aux : Sig) :
    h a = none →
    interp_state (h_sum heap_handler other) (heap_read (E := heapE ⊕ₑ G) (B := B) a)
      ((h, allocs), aux) = .stuck := by
  intro H
  rw [heap_read, CTree.trigger', interp_heap_vis', heap_handler_rd_none a h allocs aux H,
    stuck_bind]

theorem interp_heap_wr_stuck (a v : Nat) (h allocs : Heap) (aux : Sig) :
    h a = none →
    interp_state (h_sum heap_handler other) (heap_write (E := heapE ⊕ₑ G) (B := B) a v)
      ((h, allocs), aux) = .stuck := by
  intro H
  rw [heap_write, CTree.trigger', interp_heap_vis', heap_handler_wr_none a h allocs aux v H,
    stuck_bind]

theorem interp_heap_cas_success {X : Type} (a expected desired : Nat) (h allocs : Heap) (aux : Sig)
    (k : Bool → CTree.{0,0} (heapE ⊕ₑ G) B X) :
    h a = some expected →
    interp_state (h_sum heap_handler other) (heap_cas a expected desired >>= k)
      ((h, allocs), aux) ~
      interp_state (h_sum heap_handler other) (k true) ((upd h a desired, allocs), aux) := by
  intro H
  rw [heap_cas, heap_trigger_bind, interp_heap_vis',
    heap_handler_cas_success a expected desired h allocs aux H, pure_bind']
  exact sb_guard _

theorem interp_heap_cas_failure {X : Type} (a expected desired current : Nat) (h allocs : Heap)
    (aux : Sig) (k : Bool → CTree.{0,0} (heapE ⊕ₑ G) B X) :
    h a = some current → current ≠ expected →
    interp_state (h_sum heap_handler other) (heap_cas a expected desired >>= k)
      ((h, allocs), aux) ~
      interp_state (h_sum heap_handler other) (k false) ((h, allocs), aux) := by
  intro H N
  rw [heap_cas, heap_trigger_bind, interp_heap_vis',
    heap_handler_cas_failure a expected desired current h allocs aux H N, pure_bind']
  exact sb_guard _

theorem interp_heap_cas_missing {X : Type} (a expected desired : Nat) (h allocs : Heap) (aux : Sig)
    (k : Bool → CTree.{0,0} (heapE ⊕ₑ G) B X) :
    h a = none →
    interp_state (h_sum heap_handler other) (heap_cas a expected desired >>= k)
      ((h, allocs), aux) ~ (CTree.stuck : CTree.{0,0} F B (X × (ManagedHeap × Sig))) := by
  intro H
  rw [heap_cas, heap_trigger_bind, interp_heap_vis',
    heap_handler_cas_missing a expected desired h allocs aux H, stuck_bind]
  exact sbisim_refl _

theorem interp_heap_alloc_zero (h allocs : Heap) (aux : Sig) :
    interp_state (h_sum heap_handler other) (heap_alloc (E := heapE ⊕ₑ G) (B := B) 0)
      ((h, allocs), aux) = .stuck := by
  rw [heap_alloc, CTree.trigger', interp_heap_vis', heap_handler_alloc_zero h allocs aux,
    stuck_bind]

theorem interp_heap_alloc_first {X : Type} (h allocs : Heap) (size base : Nat) (aux : Sig)
    (k : Nat → CTree.{0,0} (heapE ⊕ₑ G) B X) :
    0 < size → 0 < base → block_free h base size →
    (∀ j, 0 < j → j < base → ¬ block_free h j size) →
    interp_state (h_sum heap_handler other) (heap_alloc size >>= k) ((h, allocs), aux) ~
      interp_state (h_sum heap_handler other) (k base)
        (managed_alloc (h, allocs) base size, aux) := by
  intro Pos B' Free First
  rw [heap_alloc, heap_trigger_bind, interp_heap_vis']
  exact sbisim_trans
    ((heap_handler_alloc_first_guards h allocs size base aux Pos B' Free First).bind _).sbisim
    (sb_guard _)

/-- A valid free continues with the released memory. -/
theorem interp_heap_free {X : Type} (base : Nat) (memory memory' : ManagedHeap) (aux : Sig)
    (k : PUnit → CTree.{0,0} (heapE ⊕ₑ G) B X) :
    managed_free memory base = some memory' →
    interp_state (h_sum heap_handler other) (heap_free base >>= k) (memory, aux) ~
      interp_state (h_sum heap_handler other) (k ⟨⟩) (memory', aux) := by
  intro H
  rw [heap_free, heap_trigger_bind, interp_heap_vis', heap_handler_free base memory memory' aux H,
    pure_bind']
  exact sb_guard _

/-- An invalid free never runs its continuation. -/
theorem interp_heap_free_invalid {X : Type} (base : Nat) (memory : ManagedHeap) (aux : Sig)
    (k : PUnit → CTree.{0,0} (heapE ⊕ₑ G) B X) :
    managed_free memory base = none →
    interp_state (h_sum heap_handler other) (heap_free base >>= k) (memory, aux) ~
      (CTree.stuck : CTree.{0,0} F B (X × (ManagedHeap × Sig))) := by
  intro H
  rw [heap_free, heap_trigger_bind, interp_heap_vis', heap_handler_free_invalid base memory aux H,
    stuck_bind]
  exact sbisim_refl _

end HeapInterp

/-! ## Observable checked-heap equations -/

section HandlerWEquations
variable {W : Type} {B : Effect.{0}} {Sig : Type} (snapshot : ManagedHeap → W)

theorem heap_handlerW_rd_some (a : Nat) (h allocs : Heap) (aux : Sig) (v : Nat) :
    h a = some v →
    heap_handlerW (B := B) snapshot (.read a) ((h, allocs), aux) =
      (pure (v, ((h, allocs), aux)) : ctreeW.{0,0} W B _) := by
  intro H
  simp [heap_handlerW, h_instr, heap_handler_rd_some a h allocs aux v H, heap_mutation_obs]

theorem heap_handlerW_rd_none (a : Nat) (h allocs : Heap) (aux : Sig) :
    h a = none →
    heap_handlerW (B := B) snapshot (.read a) ((h, allocs), aux) = (.stuck : ctreeW.{0,0} W B _) := by
  intro H
  simp [heap_handlerW, h_instr, heap_handler_rd_none a h allocs aux H]

theorem heap_handlerW_wr_some (a : Nat) (h allocs : Heap) (aux : Sig) (v old : Nat) :
    h a = some old →
    heap_handlerW (B := B) snapshot (.write a v) ((h, allocs), aux) =
      (log (snapshot (upd h a v, allocs)) >>= fun _ => pure (⟨⟩, ((upd h a v, allocs), aux)) :
        ctreeW.{0,0} W B _) := by
  intro H
  simp [heap_handlerW, h_instr, heap_handler_wr_some a h allocs aux v old H, heap_mutation_obs,
    log]

theorem heap_handlerW_wr_none (a : Nat) (h allocs : Heap) (aux : Sig) (v : Nat) :
    h a = none →
    heap_handlerW (B := B) snapshot (.write a v) ((h, allocs), aux) = (.stuck : ctreeW.{0,0} W B _) := by
  intro H
  simp [heap_handlerW, h_instr, heap_handler_wr_none a h allocs aux v H]

theorem heap_handlerW_cas_success (a expected desired : Nat) (h allocs : Heap) (aux : Sig) :
    h a = some expected →
    heap_handlerW (B := B) snapshot (.cas a expected desired) ((h, allocs), aux) =
      (log (snapshot (upd h a desired, allocs)) >>= fun _ =>
        pure (true, ((upd h a desired, allocs), aux)) : ctreeW.{0,0} W B _) := by
  intro H
  simp [heap_handlerW, h_instr, heap_handler_cas_success a expected desired h allocs aux H,
    heap_mutation_obs, log]

theorem heap_handlerW_cas_failure (a expected desired current : Nat) (h allocs : Heap)
    (aux : Sig) :
    h a = some current → current ≠ expected →
    heap_handlerW (B := B) snapshot (.cas a expected desired) ((h, allocs), aux) =
      (pure (false, ((h, allocs), aux)) : ctreeW.{0,0} W B _) := by
  intro H N
  simp [heap_handlerW, h_instr, heap_mutation_obs,
    heap_handler_cas_failure a expected desired current h allocs aux H N]

theorem heap_handlerW_cas_missing (a expected desired : Nat) (h allocs : Heap) (aux : Sig) :
    h a = none →
    heap_handlerW (B := B) snapshot (.cas a expected desired) ((h, allocs), aux) =
      (.stuck : ctreeW.{0,0} W B _) := by
  intro H
  simp [heap_handlerW, h_instr, heap_handler_cas_missing a expected desired h allocs aux H]

theorem heap_handlerW_free (base : Nat) (memory memory' : ManagedHeap) (aux : Sig) :
    managed_free memory base = some memory' →
    heap_handlerW (B := B) snapshot (.free base) (memory, aux) =
      (match base with
       | 0 => pure (⟨⟩, (memory', aux))
       | _ + 1 => log (snapshot memory') >>= fun _ => pure (⟨⟩, (memory', aux)) :
        ctreeW.{0,0} W B _) := by
  intro H
  cases base <;>
    simp [heap_handlerW, h_instr, heap_handler_free _ memory memory' aux H, heap_mutation_obs, log]

theorem heap_handlerW_free_invalid (base : Nat) (memory : ManagedHeap) (aux : Sig) :
    managed_free memory base = none →
    heap_handlerW (B := B) snapshot (.free base) (memory, aux) = (.stuck : ctreeW.{0,0} W B _) := by
  intro H
  simp [heap_handlerW, h_instr, heap_handler_free_invalid base memory aux H]

theorem heap_handlerW_alloc_zero (h allocs : Heap) (aux : Sig) :
    heap_handlerW (B := B) snapshot (.alloc 0) ((h, allocs), aux) = (.stuck : ctreeW.{0,0} W B _) := by
  simp [heap_handlerW, h_instr, heap_handler_alloc_zero h allocs aux]

theorem heap_handlerW_alloc_first_guards (h allocs : Heap) (size base : Nat) (aux : Sig) :
    0 < size → 0 < base → block_free h base size →
    (∀ j, 0 < j → j < base → ¬ block_free h j size) →
    GuardPrefix (base - 1) (heap_handlerW (B := B) snapshot (.alloc size) ((h, allocs), aux))
      (log (snapshot (managed_alloc (h, allocs) base size)) >>= fun _ =>
        pure (base, (managed_alloc (h, allocs) base size, aux))) := by
  intro Pos Base Free First
  exact ((heap_handler_alloc_first_guards h allocs size base aux
    Pos Base Free First).translate _).bind _

theorem heap_handlerW_alloc_first (h allocs : Heap) (size base : Nat) (aux : Sig) :
    0 < size → 0 < base → block_free h base size →
    (∀ j, 0 < j → j < base → ¬ block_free h j size) →
    heap_handlerW (B := B) snapshot (.alloc size) ((h, allocs), aux) ~
      (log (snapshot (managed_alloc (h, allocs) base size)) >>= fun _ =>
        pure (base, (managed_alloc (h, allocs) base size, aux)) : ctreeW.{0,0} W B _) := by
  intro Pos Base Free First
  exact (heap_handlerW_alloc_first_guards snapshot h allocs size base aux Pos Base Free First).sbisim

theorem heap_handlerW_alloc_no_space_guards (h allocs : Heap) (size : Nat) (aux : Sig) :
    0 < size → (∀ j, 0 < j → ¬ block_free h j size) →
    GuardDiverges (heap_handlerW (B := B) snapshot (.alloc size) ((h, allocs), aux)) := by
  intro Pos Full
  exact ((heap_handler_alloc_no_space_guards h allocs size aux Pos Full).translate _).bind _

theorem heap_handlerW_alloc_no_space (h allocs : Heap) (size : Nat) (aux : Sig) :
    0 < size → (∀ j, 0 < j → ¬ block_free h j size) →
    heap_handlerW (B := B) snapshot (.alloc size) ((h, allocs), aux) ~
      (CTree.spin : ctreeW.{0,0} W B (Nat × ManagedHeap × Sig)) := by
  intro Pos Full
  exact (heap_handlerW_alloc_no_space_guards snapshot h allocs size aux Pos Full).sbisim_spin

end HandlerWEquations

/-! ## Observable heap interpretation and continuations -/

section HeapWInterp
variable {W : Type} {G B : Effect.{0}} {Sig : Type} (snapshot : ManagedHeap → W)
  (other : (e : G.I) → StateT (ManagedHeap × Sig) (ctreeW.{0,0} W B) (G.O e))

theorem interp_heapW_rd {X : Type} (a : Nat) (h allocs : Heap) (aux : Sig) (v : Nat)
    (k : Nat → CTree.{0,0} (heapE ⊕ₑ G) B X) :
    h a = some v →
    interp_state (h_sum (heap_handlerW snapshot) other) (heap_read a >>= k) ((h, allocs), aux) ~
      interp_state (h_sum (heap_handlerW snapshot) other) (k v) ((h, allocs), aux) := by
  intro H
  rw [heap_read, heap_trigger_bind, interp_heap_vis',
    heap_handlerW_rd_some snapshot a h allocs aux v H, pure_bind']
  exact sb_guard _

theorem interp_heapW_wr {X : Type} (a : Nat) (h allocs : Heap) (aux : Sig) (v old : Nat)
    (k : PUnit → CTree.{0,0} (heapE ⊕ₑ G) B X) :
    h a = some old →
    interp_state (h_sum (heap_handlerW snapshot) other) (heap_write a v >>= k)
      ((h, allocs), aux) ~
      (log (snapshot (upd h a v, allocs)) >>= fun _ =>
        interp_state (h_sum (heap_handlerW snapshot) other) (k ⟨⟩) ((upd h a v, allocs), aux)) := by
  intro H
  rw [heap_write, heap_trigger_bind, interp_heap_vis',
    heap_handlerW_wr_some snapshot a h allocs aux v old H]
  simp only [log, vis_bind, pure_bind']
  exact sbisim_vis_id _ _ _ fun _ => ⟨sb_guard _, rfl⟩

theorem interp_heapW_wr_present {X : Type} (a : Nat) (h allocs : Heap) (aux : Sig) (v : Nat)
    (k : PUnit → CTree.{0,0} (heapE ⊕ₑ G) B X) :
    h a ≠ none →
    interp_state (h_sum (heap_handlerW snapshot) other) (heap_write a v >>= k)
      ((h, allocs), aux) ~
      (log (snapshot (upd h a v, allocs)) >>= fun _ =>
        interp_state (h_sum (heap_handlerW snapshot) other) (k ⟨⟩) ((upd h a v, allocs), aux)) := by
  intro H
  obtain ⟨old, Hold⟩ := Option.ne_none_iff_exists'.1 H
  exact interp_heapW_wr snapshot other a h allocs aux v old k Hold

theorem interp_heapW_cas_success {X : Type} (a expected desired : Nat) (h allocs : Heap)
    (aux : Sig) (k : Bool → CTree.{0,0} (heapE ⊕ₑ G) B X) :
    h a = some expected →
    interp_state (h_sum (heap_handlerW snapshot) other) (heap_cas a expected desired >>= k)
      ((h, allocs), aux) ~
      (log (snapshot (upd h a desired, allocs)) >>= fun _ =>
        interp_state (h_sum (heap_handlerW snapshot) other) (k true)
          ((upd h a desired, allocs), aux)) := by
  intro H
  rw [heap_cas, heap_trigger_bind, interp_heap_vis',
    heap_handlerW_cas_success snapshot a expected desired h allocs aux H]
  simp only [log, vis_bind, pure_bind']
  exact sbisim_vis_id _ _ _ fun _ => ⟨sb_guard _, rfl⟩

theorem interp_heapW_cas_failure {X : Type} (a expected desired current : Nat) (h allocs : Heap)
    (aux : Sig) (k : Bool → CTree.{0,0} (heapE ⊕ₑ G) B X) :
    h a = some current → current ≠ expected →
    interp_state (h_sum (heap_handlerW snapshot) other) (heap_cas a expected desired >>= k)
      ((h, allocs), aux) ~
      interp_state (h_sum (heap_handlerW snapshot) other) (k false) ((h, allocs), aux) := by
  intro H N
  rw [heap_cas, heap_trigger_bind, interp_heap_vis',
    heap_handlerW_cas_failure snapshot a expected desired current h allocs aux H N, pure_bind']
  exact sb_guard _

theorem interp_heapW_alloc_first {X : Type} (h allocs : Heap) (size base : Nat) (aux : Sig)
    (k : Nat → CTree.{0,0} (heapE ⊕ₑ G) B X) :
    0 < size → 0 < base → block_free h base size →
    (∀ j, 0 < j → j < base → ¬ block_free h j size) →
    interp_state (h_sum (heap_handlerW snapshot) other) (heap_alloc size >>= k)
      ((h, allocs), aux) ~
      (log (snapshot (managed_alloc (h, allocs) base size)) >>= fun _ =>
        interp_state (h_sum (heap_handlerW snapshot) other) (k base)
          (managed_alloc (h, allocs) base size, aux)) := by
  intro Pos Base Free First
  rw [heap_alloc, heap_trigger_bind, interp_heap_vis']
  refine sbisim_trans ((heap_handlerW_alloc_first_guards snapshot h allocs size base aux
    Pos Base Free First).bind _).sbisim ?_
  simp only [log, vis_bind, pure_bind']
  exact sbisim_vis_id _ _ _ fun _ => ⟨sb_guard _, rfl⟩

theorem interp_heapW_free {X : Type} (base : Nat) (memory memory' : ManagedHeap) (aux : Sig)
    (k : PUnit → CTree.{0,0} (heapE ⊕ₑ G) B X) :
    managed_free memory base = some memory' →
    interp_state (h_sum (heap_handlerW snapshot) other) (heap_free base >>= k) (memory, aux) ~
      match base with
      | 0 => interp_state (h_sum (heap_handlerW snapshot) other) (k ⟨⟩) (memory', aux)
      | _ + 1 => log (snapshot memory') >>= fun _ =>
          interp_state (h_sum (heap_handlerW snapshot) other) (k ⟨⟩) (memory', aux) := by
  intro H
  rw [heap_free, heap_trigger_bind, interp_heap_vis',
    heap_handlerW_free snapshot base memory memory' aux H]
  cases base with
  | zero => simp only [pure_bind']; exact sb_guard _
  | succ n =>
    simp only [log, vis_bind, pure_bind']
    exact sbisim_vis_id _ _ _ fun _ => ⟨sb_guard _, rfl⟩

theorem interp_heapW_rd_missing {X : Type} (a : Nat) (h allocs : Heap) (aux : Sig)
    (k : Nat → CTree.{0,0} (heapE ⊕ₑ G) B X) :
    h a = none →
    interp_state (h_sum (heap_handlerW snapshot) other) (heap_read a >>= k) ((h, allocs), aux) ~
      (CTree.stuck : ctreeW.{0,0} W B (X × (ManagedHeap × Sig))) := by
  intro H
  rw [heap_read, heap_trigger_bind, interp_heap_vis',
    heap_handlerW_rd_none snapshot a h allocs aux H, stuck_bind]
  exact sbisim_refl _

theorem interp_heapW_wr_missing {X : Type} (a v : Nat) (h allocs : Heap) (aux : Sig)
    (k : PUnit → CTree.{0,0} (heapE ⊕ₑ G) B X) :
    h a = none →
    interp_state (h_sum (heap_handlerW snapshot) other) (heap_write a v >>= k)
      ((h, allocs), aux) ~ (CTree.stuck : ctreeW.{0,0} W B (X × (ManagedHeap × Sig))) := by
  intro H
  rw [heap_write, heap_trigger_bind, interp_heap_vis',
    heap_handlerW_wr_none snapshot a h allocs aux v H, stuck_bind]
  exact sbisim_refl _

theorem interp_heapW_cas_missing {X : Type} (a expected desired : Nat) (h allocs : Heap)
    (aux : Sig) (k : Bool → CTree.{0,0} (heapE ⊕ₑ G) B X) :
    h a = none →
    interp_state (h_sum (heap_handlerW snapshot) other) (heap_cas a expected desired >>= k)
      ((h, allocs), aux) ~ (CTree.stuck : ctreeW.{0,0} W B (X × (ManagedHeap × Sig))) := by
  intro H
  rw [heap_cas, heap_trigger_bind, interp_heap_vis',
    heap_handlerW_cas_missing snapshot a expected desired h allocs aux H, stuck_bind]
  exact sbisim_refl _

theorem interp_heapW_alloc_zero {X : Type} (h allocs : Heap) (aux : Sig)
    (k : Nat → CTree.{0,0} (heapE ⊕ₑ G) B X) :
    interp_state (h_sum (heap_handlerW snapshot) other) (heap_alloc 0 >>= k) ((h, allocs), aux) ~
      (CTree.stuck : ctreeW.{0,0} W B (X × (ManagedHeap × Sig))) := by
  rw [heap_alloc, heap_trigger_bind, interp_heap_vis',
    heap_handlerW_alloc_zero snapshot h allocs aux, stuck_bind]
  exact sbisim_refl _

theorem interp_heapW_free_invalid {X : Type} (base : Nat) (memory : ManagedHeap) (aux : Sig)
    (k : PUnit → CTree.{0,0} (heapE ⊕ₑ G) B X) :
    managed_free memory base = none →
    interp_state (h_sum (heap_handlerW snapshot) other) (heap_free base >>= k) (memory, aux) ~
      (CTree.stuck : ctreeW.{0,0} W B (X × (ManagedHeap × Sig))) := by
  intro H
  rw [heap_free, heap_trigger_bind, interp_heap_vis',
    heap_handlerW_free_invalid snapshot base memory aux H, stuck_bind]
  exact sbisim_refl _

end HeapWInterp

-- Not ported: the local Ltacs `heap_event`, `heapW_event`, `heapW_log` (replaced by the private
-- lemmas `interp_heap_vis'` and `heap_trigger_bind`). Added: `alloc_search_guards` (the guard-count
-- form of the search, from which `alloc_search_first`/`alloc_search_bind_guards` follow).

end Tisl
