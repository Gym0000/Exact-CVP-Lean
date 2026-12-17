import ExactCVP.ReleaseShotStoreAccess

/-! # Preservation of the caller and the complete decode ABI -/

namespace CVPRelease.ShotStore

open LinftySVP.Algorithm (Memory Program State bits run)
open LinftySVP.Algorithm.Structured (At)
open SVPBoost (Reply Ready)

variable {P : Program} {s t v : State} {m : Memory} {x : List Bool}
  {F p out d dest n l w k : ℕ} {r : Reply n}

/-- The guest input starts no earlier than the end of this row. The
decoder ABI already places both remaining buffers beyond the input. -/
theorem layout_of_start (h : Decode.Start F p out d n s x)
    (high : 258 ≤ dest) (before : dest+n ≤ p) : Layout F d dest n := by
  have := h.above
  have := h.sep
  have := h.array
  have := h.fit
  exact ⟨high, by omega, by omega⟩

namespace Returned

variable (h : Returned P F d dest l w r s t)
include h

/-- All unmodified arguments, tagged input cells, and the clean bank
survive even at intermediate loop states. -/
theorem prefix_start (st : Decode.Start F p out d n s x) (before : dest+n ≤ p)
    (le : k ≤ ticks n) (hv : v ∈ (run P k s).support) : Decode.Start F p out d n v x := by
  obtain ⟨live, _, _, fr⟩ := h.prefix_state le hv
  have hi := h.layout.high
  have free (a : ℕ) (ha : p ≤ a) : v.mem a = s.mem a := fr _ (by rw [mem_writes]; omega)
  refine ⟨⟨⟨live, Input.run_wellFormed st.well hv, ?_, ?_, st.high, st.low, st.fits,
    (free _ le_rfl).trans st.header, fun i => (free _ (by omega)).trans (st.tags i),
    h.prefix_clean st.clean le hv⟩, ?_, st.above, st.room⟩, st.aboveControl, st.pos, st.rank,
    ?_, ?_, st.sep, st.array⟩
  · exact (fr _ (by rw [mem_writes]; omega)).trans st.bank
  · exact (fr _ (by rw [mem_writes]; omega)).trans st.ptr
  · exact (fr _ (by rw [mem_writes]; omega)).trans st.dest
  · exact (fr _ (by rw [mem_writes]; omega)).trans st.expected
  · exact (fr _ (by rw [mem_writes]; omega)).trans st.dst

theorem prefix_ready (st : Ready F p out d n s x) (before : dest+n ≤ p)
    (le : k ≤ ticks n) (hv : v ∈ (run P k s).support) : Ready F p out d n v x := by
  have fr := h.writePrefix.frame k le v hv
  have := h.layout.high
  exact ⟨h.prefix_start st.start before le hv,
    (fr _ (by rw [mem_writes]; omega)).trans st.saved,
    (fr _ (by rw [mem_writes]; omega)).trans st.zero⟩

theorem preserve_start (st : Decode.Start F p out d n s x) (before : dest+n ≤ p) :
    Decode.Start F p out d n t x := h.prefix_start st before le_rfl h.move.reachable

theorem ready (st : Ready F p out d n s x) (before : dest+n ≤ p) :
    Ready F p out d n t x := h.prefix_ready st before le_rfl h.move.reachable

/-- All the initial decoded words survive, including any partial parse
and arbitrary untouched suffix. -/
theorem decoded (a : ℕ) (ha : d ≤ a) : t.mem a = s.mem a := by
  have := h.layout.high
  have := h.layout.sep
  exact h.frame _ (by rw [mem_writes]; omega)

end Returned

/-- Build the logical observation from physical memory, testing the flag
before requiring an operand bound. -/
theorem reading_of_memory (bit : Tags.IsBit (m 2))
    (wide : m 2 = 1 → ∀ i : Fin n, bits (m (d+i.val)) ≤ w) :
    Reading d (Decode.observe n d m) m ∧ Fits w (Decode.observe n d m) := by
  rcases bit with no | yes
  · rw [Decode.observe, ite_eq_right (by omega)]
    exact ⟨⟨no, fun _ he => by cases he⟩, fits_none n w⟩
  · rw [Decode.observe, ite_eq_left yes]
    exact ⟨⟨yes, fun _ he => Option.some.inj he ▸ (show Edge.RowAt m d
      (fun i : Fin n => m (d+i.val)) from fun _ => rfl)⟩, wide yes⟩

/-- Memory-only interface. No decoder history or promises about the
solver are needed to run the code. -/
theorem from_memory (lay : Layout F d dest n) (rank : s.mem 12 = (n : ℤ))
    (src : s.mem 13 = (d : ℤ)) (left : s.mem 125 = (l : ℤ)) (ptr : s.mem 126 = (dest : ℤ))
    (pos : 0 < l) (bit : Tags.IsBit (s.mem 2))
    (wide : s.mem 2 = 1 → ∀ i : Fin n, bits (s.mem (d+i.val)) ≤ w)
    (live : s.halted = false) (pl : At P s.pc (code s.pc)) :
    ∃ t, Returned P F d dest l w (Decode.observe n d s.mem) s t := by
  obtain ⟨read, fit⟩ := reading_of_memory bit wide
  exact placed_run lay ⟨read, rank, src, left, ptr, pos⟩ fit live pl

theorem from_ready (st : Ready F p out d n s x) (high : 258 ≤ dest) (before : dest+n ≤ p)
    (left : s.mem 125 = (l : ℤ)) (ptr : s.mem 126 = (dest : ℤ)) (pos : 0 < l)
    (bit : Tags.IsBit (s.mem 2))
    (wide : s.mem 2 = 1 → ∀ i : Fin n, bits (s.mem (d+i.val)) ≤ w)
    (pl : At P s.pc (code s.pc)) :
    ∃ t, Returned P F d dest l w (Decode.observe n d s.mem) s t ∧ Ready F p out d n t x := by
  obtain ⟨t, ret⟩ := from_memory (layout_of_start st.start high before) st.expected st.dst
    left ptr pos bit wide st.live pl
  exact ⟨t, ret, ret.ready st before⟩

/-- On rejection use zero payload bits and no hypothesis on the decoded array. -/
theorem reject (st : Ready F p out d n s x) (high : 258 ≤ dest) (before : dest+n ≤ p)
    (left : s.mem 125 = (l : ℤ)) (ptr : s.mem 126 = (dest : ℤ)) (pos : 0 < l)
    (bad : s.mem 2 = 0) (pl : At P s.pc (code s.pc)) :
    ∃ t, Returned P F d dest l 0 (none : Reply n) s t ∧ Ready F p out d n t x ∧
      NoLoad P s (ticks n) ∧ ∀ i : Fin n, t.mem (dest+i.val) = 0 := by
  obtain ⟨t, ret, ready⟩ := from_ready (w := 0) st high before left ptr pos (.inl bad)
    (fun yes => by omega) pl
  rw [Decode.observe, ite_eq_right (by omega)] at ret
  exact ⟨t, ret, ready, ret.no_load rfl, ret.result.row⟩

end CVPRelease.ShotStore
