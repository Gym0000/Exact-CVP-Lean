import ExactCVP.ReleaseDecodeCursor

/-!
# Access safety of the entire deterministic suffix

The statement uses the RAM's instruction footprints, at the physical
pre-step memories. A high address is either a validated input tag or
the destination of an actual store. Failed gates cause neither access.
-/

namespace CVPRelease.Decode

open Guest
open LinftySVP.Algorithm (Program State Memory Instr run run_add WellFormed
  run_support_extend peak_le_initial_plus_twice_elapsed)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered (AtSteps memoryAddresses operands)
open CVPBase.Encoding (Signed)
open Parse.Dynamic (domain mem_domain)

variable {P : Program} {s t v : State} {F out d n C j k : ℕ} {g : Memory}
  {fs : List Signed} {tail : List Bool}

namespace Returned

variable (h : Returned P F out d n C g s t fs tail j)
include h

/-- The RAM could fetch a load only in the middle stage. -/
theorem load (early : k < j) (hv : v ∈ (run P k s).support)
    (hit : P[v.pc]? = some (.load 2 1)) :
    0 < v.mem 0 ∧ out+2 ≤ (v.mem 1).toNat ∧
      (v.mem 1).toNat < out+2+(stream C g).length := by
  obtain ⟨u, w, l, st, rfl⟩ := h.stages
  obtain ⟨init, middle, last⟩ := image_parts h.placed
  by_cases first : k < 4
  · have mem := fetched h.source.block.steps h.start init first hv hit
    exact (init_no_load mem 2 1 rfl).elim
  have up : u.pc = s.pc + 4 := st.init.pc
  have after : v ∈ (run P (k-4) u).support := by
    rw [← Input.continue_run (show run P 4 s = PMF.pure u from st.init.span.run),
      Nat.add_sub_of_le (by omega)]
    exact hv
  by_cases second : k-4 < l
  · obtain ⟨ptr, len, dst, _⟩ := h.source.prepared st.init
    exact load_bound (by rw [up]; exact middle) st.init.live ptr len dst h.source.layout.dst
      st.parse second after hit
  have endRun : v ∈ (run P (k-4-l) w).support := by
    rw [← st.parse.resume, Nat.add_sub_of_le (by omega)]
    exact after
  have rank := (st.check.frame 12 (by simp)).symm.trans h.result.expected
  have flag : w.mem 9 = 0 ∨ w.mem 9 = 1 := by rw [st.parse.result.flag]; split <;> simp
  have block := Parse.rank_block st.parse.result.count rank flag h.count_lt.le
  have mem := fetched block.steps st.parse.live (P := P)
    (by rw [st.parse.pc, up]; exact last) (by change k-4-l < 5; omega) endRun hit
  exact (rank_no_load mem 2 1 rfl).elim

/-- The tag read by the single load instruction is the original bit.
The sole other possible high access is a table write whose two operands
are registers. The previous table contents are never read. -/
theorem accesses :
    AtSteps P j s (fun m i => ∀ a ∈ memoryAddresses m i, 257 ≤ a →
      (i = .load 2 1 ∧ a = (m 1).toNat ∧ 0 < m 0 ∧ s.mem 225 = 1 ∧
        marked C g = true ∧ ∃ l, ∃ hl : l < (stream C g).length,
          a = out+2+l ∧ m a = if (stream C g)[l] then 2 else 1) ∨
      (i = .store 7 5 ∧ a = (m 7).toNat ∧ d ≤ a ∧ a < d + fs.length ∧
        operands m i = [m 7, m 5])) := by
  intro k early v hv live i hit a ha hi
  have localI := List.all_eq_true.mp (local_image s.pc) i
    (fetched h.steps h.start h.placed early hv hit)
  rcases high_access localI ha hi with ⟨rfl, eq⟩ | ⟨rfl, eq⟩
  · obtain ⟨pos, start, stop⟩ := h.load early hv hit
    have ok : marked C g = true := by
      by_contra bad
      rw [stream, ite_eq_right bad, List.length_nil] at stop
      omega
    have low := h.source.low
    have sep := h.source.sep
    have len := h.source.short
    have saved := h.writes.frame _ early.le v hv
    have same : v.mem a = s.mem a := saved _ (by rw [mem_domain]; omega)
    obtain ⟨l, al⟩ := Nat.exists_eq_add_of_le (show out+2 ≤ a by omega)
    have hl : l < (stream C g).length := by omega
    exact Or.inl ⟨rfl, eq, pos, h.source.gate.mpr ok, ok, l, hl, al,
      same.trans (by rw [al]; exact h.source.guarded.2 l hl)⟩
  · have written := h.writes k early v hv live _ hit a (by rw [eq]; rfl)
    rw [mem_domain] at written
    exact Or.inr ⟨rfl, eq, by omega, by omega, rfl⟩

/-- No memory word above control is touched in any step following a
rejected gate. Even the first dirty output cell is left alone. -/
theorem failed_gate (bad : s.mem 225 = 0) :
    stream C g = [] ∧ fs = [] ∧ tail = [] ∧ j ≤ 18 ∧
    t.mem 2 = 0 ∧ t.mem 11 = 0 ∧ t.mem 7 = ↑d ∧
    (∀ i ≥ 257, t.mem i = s.mem i) ∧
    AtSteps P j s (fun m i => ∀ a ∈ memoryAddresses m i, a < 257) := by
  have no : marked C g ≠ true := fun ok =>
    zero_ne_one (bad.symm.trans (h.source.gate.mpr ok))
  have zero : stream C g = [] := by rw [stream, ite_eq_right no]
  have count := h.result.parsed.split.count
  rw [zero, List.length_nil] at count
  have empty : fs = [] := List.eq_nil_of_length_eq_zero (by omega)
  have endEq : tail = [] := List.eq_nil_of_length_eq_zero (by omega)
  have duration : j ≤ 18 := by
    obtain ⟨_, _, _, stages, size⟩ := h.stages
    have := stages.parse.duration
    rw [zero, List.length_nil] at this
    omega
  have pos := h.source.pos
  refine ⟨zero, empty, endEq, duration, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h.result.flag, ite_eq_right (by omega)]
  · simp [h.result.parsed.count, empty]
  · simp [h.result.parsed.next, empty]
  · intro i hi
    exact h.frame i (by rw [mem_domain]; omega)
  · intro l hl u hu live i hit a ha
    by_contra! high
    rcases h.accesses l hl u hu live i hit a ha high with read | write
    · exact no read.2.2.2.2.1
    · obtain ⟨_, _, _, _, _⟩ := write
      omega

/-- The bank is clean and the export remains valid throughout decoding.
All prefix observations here use the same returned state and clock. -/
theorem prefix_bounds (cl : Clean F s.mem) {len : ℕ} (copy : Export.Result out C len g s.mem)
    (wf : WellFormed s) (le : k ≤ j) (hv : v ∈ (run P k s).support) :
    v.halted = false ∧ WellFormed v ∧ v.time ≤ t.time ∧ v.peak ≤ t.peak ∧
    SameOutside (domain d fs.length) s.mem v.mem ∧
    Clean F v.mem ∧ Export.Result out C len g v.mem := by
  obtain ⟨u, hu, rest⟩ := run_support_extend _ _ _ le hv
  rw [h.law, PMF.mem_support_pure_iff] at hu
  subst u
  obtain ⟨time, peak⟩ := FasterSVP.RAM.run_mono _ _ _ _ rest
  have fr := h.writes.frame _ le v hv
  exact ⟨Export.live_before rest h.live, Export.well_after wf hv, time, peak,
    fr, h.bank fr cl, h.exported fr copy⟩

end Returned

#print axioms Returned.load
#print axioms Returned.accesses
#print axioms Returned.failed_gate
#print axioms Returned.prefix_bounds

end CVPRelease.Decode
