import ExactCVP.ReleaseTagsExport

/-!
# Physical boundary cases

The fixtures start the actual exporter at PC 3 with arbitrary caller
dirt, a four-entry journal and room for exactly three tags. The eraser
hands off to the gate at PC 34. A halt follows the live return at PC 56.
-/

namespace CVPRelease.Tags.Boundary

open Guest
open LinftySVP.Algorithm (Program Memory State init run bits space loadBits loadBits_header
  loadBits_support_subset)

def program : Program := [.halt, .halt, .halt] ++ exportCode 3 ++ [.halt]
def journal : List ℕ := [0, 1, 2, 3]

noncomputable def start (g : Memory) (dirty : ℕ → ℤ) : State :=
  { init (Export.Fixtures.host 261 257 3 g journal dirty) with pc := 3, time := 73 }

structure Case (g : Memory) (dirty : ℕ → ℤ) (v t : State) : Prop where
  full : Exported program 261 257 3 3 g journal (start g dirty) t
  copied : Export.Released program 261 257 3 3 g journal (start g dirty) v
  gate : Returned program 261 257 34 3 4 g v t
  live : t.halted = false
  stop : t.pc = 56
  caller : t.mem 219 = dirty 219
  control : t.mem 256 = dirty 256

variable {g : Memory} {dirty : ℕ → ℤ} {x : List Bool} {i : ℕ}

theorem execute (cover : ∀ a, g a ≠ 0 → a ∈ journal) (dirty : ℕ → ℤ) :
    ∃ v t, Case g dirty v t := by
  have pl : Placed program 3 (exportCode 3) := placed_export [.halt, .halt, .halt] [.halt]
  have input : Export.Input 261 257 3 g journal (start g dirty).mem :=
    Export.Fixtures.input (by decide) (by decide) cover dirty
  obtain ⟨t, result⟩ := run_export (s := start g dirty) rfl rfl pl input
  obtain ⟨v, copy, stamp⟩ := result.middle
  refine ⟨v, t, result, copy, stamp, result.path.live, result.stop, ?_, ?_⟩
  · rw [result.frame 219 (by decide) (by decide) (by decide)]
    change Export.Fixtures.host 261 257 3 g journal dirty 219 = _
    rw [Export.Fixtures.host_low (by decide)]
    rfl
  · rw [result.frame 256 (by decide) (by decide) (by decide)]
    change Export.Fixtures.host 261 257 3 g journal dirty 256 = _
    rw [Export.Fixtures.host_low (by decide)]
    rfl

theorem cover_bits (small : x.length ≤ 3) : ∀ a, loadBits x a ≠ 0 → a ∈ journal := by
  intro a ha
  have bound := Finset.mem_range.mp (loadBits_support_subset x (Finsupp.mem_support_iff.mpr ha))
  simp only [journal, List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem edited (small : x.length ≤ 3) (hi : i ≤ 3) (z : ℤ) (dirty : ℕ → ℤ) :
    ∃ v t, Case ((loadBits x).update i z) dirty v t := by
  apply execute
  intro a ha
  by_cases eq : a = i
  · simp only [journal, List.mem_cons, List.not_mem_nil, or_false]
    omega
  · rw [Finsupp.update_apply, ite_eq_right eq] at ha
    exact cover_bits small a ha

/-- Even a valid zero header, with status one, cannot supply a marker.
There is no first-tag load from leftover caller memory. -/
theorem empty (dirty : ℕ → ℤ) :
    ∃ v t, Case (loadBits []) dirty v t ∧ v.mem 224 = 1 ∧ t.mem 225 = 0 ∧
      Export.Visits 257 program v t 13 [257] := by
  obtain ⟨v, t, h⟩ := execute (cover_bits (x := []) (by decide)) dirty
  have auth := (h.copied.stores (Wire.stores_loadBits []) (by decide)).1
  have count0 : count 3 4 (loadBits []) = 0 := by
    rw [count, loadBits_header]
    decide
  have raw := h.gate.toRaw
  rw [count0] at raw
  exact ⟨v, t, h, auth, raw.empty, raw.path.visits⟩

theorem failure (dirty : ℕ → ℤ) :
    ∃ v t, Case (loadBits [false]) dirty v t ∧ v.mem 224 = 1 ∧ t.mem 225 = 0 := by
  obtain ⟨v, t, h⟩ := execute (cover_bits (x := [false]) (by decide)) dirty
  obtain ⟨auth, stored⟩ := h.copied.stores (Wire.stores_loadBits [false]) (by decide)
  exact ⟨v, t, h, auth, h.gate.toRaw.failure_marker stored⟩

/-- The zero-dimensional canonical answer has a genuine true marker
and a zero-length decoding interval. -/
theorem rank_zero (dirty : ℕ → ℤ) (z : Spec.Coeff 0) :
    ∃ v t, Case (loadBits [true]) dirty v t ∧ Ready 257 t.mem [] ∧
      Spec.Stores (Export.view 257 t.mem) (Spec.answer z) ∧
      t.mem 226 = 259 ∧ t.mem 227 = 0 ∧ run program 23 v = PMF.pure t := by
  obtain ⟨v, t, h⟩ := execute (cover_bits (x := [true]) (by decide)) dirty
  have ready := h.full.ready (Wire.stores_loadBits [true]) (by decide)
  have path := h.gate.path.run_eq
  rw [count, loadBits_header] at path
  exact ⟨v, t, h, ready, by rw [Wire.answer_zero]; exact ready.stored, ready.ptr, ready.len, path⟩

theorem full_capacity (dirty : ℕ → ℤ) :
    ∃ v t, Case (loadBits [true, false, true]) dirty v t ∧ Ready 257 t.mem [false, true] ∧
      t.mem 226 = 259 ∧ t.mem 227 = 2 ∧ t.mem 259 = 1 ∧ t.mem 260 = 2 := by
  obtain ⟨v, t, h⟩ := execute (cover_bits (x := [true, false, true]) (by decide)) dirty
  have ready := h.full.ready (Wire.stores_loadBits [true, false, true]) (by decide)
  exact ⟨v, t, h, ready, ready.ptr, ready.len, ready.tags ⟨0, by decide⟩,
    ready.tags ⟨1, by decide⟩⟩

/-- Covers negative, capacity-exceeding and journal-exceeding headers. -/
theorem rejected_header (dirty : ℕ → ℤ) (z : ℤ) (bad : z < 0 ∨ 3 < z) :
    ∃ v t, Case ((loadBits []).update 0 z) dirty v t ∧ t.mem 224 = 0 ∧ t.mem 225 = 0 ∧
      Export.Visits 257 program v t 13 [257] := by
  obtain ⟨v, t, h⟩ := edited (x := []) (i := 0) (by decide) (by decide) z dirty
  have invalid : ¬Export.Valid 3 4 (((loadBits []).update 0 z) 0) := by
    rw [Finsupp.update_apply, ite_eq_left rfl]
    unfold Export.Valid
    omega
  exact ⟨v, t, h, (h.gate.result.bad invalid).1, h.gate.bad_header invalid⟩

/-- All possible signed marker words, including sparse zero. -/
theorem marker (dirty : ℕ → ℤ) (z : ℤ) :
    ∃ v t, Case ((loadBits [true]).update 1 z) dirty v t ∧
      t.mem 225 = (if z = 2 then 1 else 0) ∧ t.mem 258 = z := by
  let m := (loadBits [true]).update 1 z
  obtain ⟨v, t, h⟩ := edited (x := [true]) (i := 1) (by decide) (by decide) z dirty
  have head : m 0 = 1 := by simp [m]
  have tag : m 1 = z := by simp [m]
  have valid : Export.Valid 3 4 (m 0) := by rw [head]; decide
  have one : count 3 4 m = 1 := by rw [count, head]; decide
  have auth := (h.gate.initial.good valid).1
  have raw := h.gate.toRaw
  rw [one] at raw
  refine ⟨v, t, h, ?_, ?_⟩
  · split
    · next eq =>
      refine raw.accept_iff.mpr ⟨auth, by decide, tag.trans eq, ?_⟩
      intro i hi
      obtain rfl := Nat.lt_one_iff.mp hi
      exact .inr (tag.trans eq)
    · next ne => exact raw.unmarked (fun eq => ne (tag.symm.trans eq))
  · have copied := h.gate.result.payload 0 (show 0 < count 3 4 m by omega)
    exact copied.trans tag

/-- The middle tag is unconstrained in size or sign. Even on failure the
machine loads both its neighbors, keeps the raw word and pays its width. -/
theorem middle_junk (dirty : ℕ → ℤ) (z : ℤ) (bad : z ≤ 0 ∨ 3 ≤ z) :
    let g := (loadBits [true, false, true]).update 2 z
    ∃ v t, Case g dirty v t ∧ v.mem 224 = 1 ∧ t.mem 225 = 0 ∧ t.mem 259 = z ∧
      run program 43 v = PMF.pure t ∧ Export.Visits 257 program v t 43 [257, 260, 259, 258] ∧
      v.time + 3 * bits z ≤ t.time ∧ t.time ≤ v.time + budget 261 34 3 g := by
  intro m
  obtain ⟨v, t, h⟩ := edited (x := [true, false, true]) (i := 2) (by decide) (by decide) z dirty
  have head : m 0 = 3 := by simp [m]
  have tag : m 2 = z := by simp [m]
  have valid : Export.Valid 3 4 (m 0) := by rw [head]; decide
  have three : count 3 4 m = 3 := by rw [count, head]; decide
  have auth := (h.gate.initial.good valid).1
  have raw := h.gate.toRaw
  rw [three] at raw
  have badTag : ¬IsTag (m (1+1)) := by change ¬IsTag (m 2); rw [tag]; unfold IsTag; omega
  have copied := h.gate.result.payload 1 (show 1 < count 3 4 m by omega)
  refine ⟨v, t, h, auth, raw.invalid (i := 1) (by decide) badTag, copied.trans tag,
    raw.path.run_eq, raw.path.visits, ?_, raw.time⟩
  have charge := (bill_bounds raw.room raw.auth 34 m).1
  have width : bits z ≤ Export.payloadBits 3 m := by
    rw [← tag]
    exact Finset.single_le_sum (f := fun i => bits (m (i+1))) (fun _ _ => Nat.zero_le _)
      (show 1 ∈ Finset.range 3 by decide)
  rw [raw.path.time]
  exact Nat.add_le_add_left ((Nat.mul_le_mul_left 3 width).trans charge) _

/-- With a fixed placement, length, capacity and journal, the gate clock
can exceed any proposed constant. The charge still fits the sparse budget. -/
theorem unbounded_junk (dirty : ℕ → ℤ) (B : ℕ) :
    ∃ (z : ℤ) (v t : State), z < 0 ∧ B < bits z ∧
      Case ((loadBits [true, false, true]).update 2 z) dirty v t ∧
      t.mem 225 = 0 ∧ t.mem 259 = z ∧ v.time + 3*B < t.time ∧
      t.time ≤ v.time + budget 261 34 3 ((loadBits [true, false, true]).update 2 z) := by
  let z : ℤ := -↑(2^B : ℕ)
  have neg : z < 0 := by unfold z; exact neg_neg_of_pos (by positivity)
  have width : B < bits z := by
    change B < z.natAbs.size
    rw [show z.natAbs = 2^B by simp [z], Nat.size_pow]
    omega
  obtain ⟨v, t, h, _, reject, kept, _, _, paid, bound⟩ :=
    middle_junk dirty z (.inl neg.le)
  exact ⟨z, v, t, neg, width, h, reject, kept, by omega, bound⟩

/-- The raw gate also respects a separately revoked authorization on an
otherwise acceptable stream. It still loads all three payload words. -/
theorem revoked (dirty : ℕ → ℤ) :
    ∃ s t, Spec.Stores (Export.view 257 s.mem) [true, false, true] ∧
      s.mem 224 = 0 ∧ Raw program 261 257 34 3 (loadBits [true, false, true]) s t ∧
      t.mem 225 = 0 ∧ Export.Visits 257 program s t 43 [257, 260, 259, 258] := by
  let g := loadBits [true, false, true]
  obtain ⟨v, _, h⟩ := execute (cover_bits (x := [true, false, true]) (by decide)) dirty
  let s : State := { v with mem := v.mem.update 224 0 }
  have same (a : ℕ) (away : a ≠ 224) : s.mem a = v.mem a :=
    (Finsupp.update_apply ..).trans (ite_eq_right away)
  have auth : s.mem 224 = 0 := by simp [s]
  have view : Export.view 257 s.mem = Export.view 257 v.mem := by
    ext i
    exact same (257+i) (by omega)
  have three : count 3 4 g = 3 := by rw [count, loadBits_header]; decide
  have raw := h.gate.toRaw
  rw [three] at raw
  have payload : Export.Payload 257 3 g s.mem :=
    fun i hi => (same _ (by omega)).trans (raw.buffer.payload i hi)
  obtain ⟨t, path⟩ := run_raw (s := s) (F := 261) raw.entryLive raw.entry raw.placement
    ((same _ (by decide)).trans raw.buffer.dst) raw.buffer.low raw.room
    ((same _ (by decide)).trans raw.header) payload (.inl auth)
  have here := (h.copied.stores (Wire.stores_loadBits _) (by decide)).2
  exact ⟨s, t, by rw [view]; exact here, auth, path, path.unauthorized (by omega), path.path.visits⟩

#print axioms program
#print axioms empty
#print axioms failure
#print axioms rank_zero
#print axioms full_capacity
#print axioms rejected_header
#print axioms marker
#print axioms middle_junk
#print axioms unbounded_junk
#print axioms revoked

end CVPRelease.Tags.Boundary
