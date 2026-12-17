import ExactCVP.ReleaseOtherRowsCost

/-! # Ordinary signed array ABI and the memory-only specialization -/

namespace CVPRelease.OtherRows

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)

open Edge (RegionFits tableView rowView)

variable {W : Window} {b : Bases} {s z : Memory} {v m n w : ℕ}
  {C : Twice.Cleared m n} {Y : IntTable v n} {h : Fin n → ℤ}

variable {P : Program} {t : State} {H L : ℕ}

/-- The four input arrays are untagged words. No list lengths, row headers,
indirection tables or products are included in their representation. -/
structure Packed (b : Bases) (C : Twice.Cleared m n) (Y : IntTable v n) (h : Fin n → ℤ)
    (s : Memory) : Prop where
  args : Args b v m n s
  matrix : WordsAt s b.matrix (zm (Matrix.of C.matrix))
  shift : WordsAt s b.shift (List.ofFn h)
  rows : WordsAt s b.rows (zm (Matrix.of Y))
  second : WordsAt s b.second (List.ofFn C.second)

theorem packed_iff : Packed b C Y h s ↔ Entry b C Y h s := by
  constructor
  · intro d
    exact ⟨d.args, Edge.tableAt_iff_words.mpr d.matrix, Edge.rowAt_iff_words.mpr d.shift,
      Edge.tableAt_iff_words.mpr d.rows, Edge.rowAt_iff_words.mpr d.second⟩
  · intro d
    exact ⟨d.args, Edge.tableAt_iff_words.mp d.matrix, Edge.rowAt_iff_words.mp d.shift,
      Edge.tableAt_iff_words.mp d.rows, Edge.rowAt_iff_words.mp d.second⟩

theorem Result.words (r : Result b C Y h z) :
    Packed b C Y h z ∧ WordsAt z b.out (zm (Matrix.of (values C Y h))) :=
  ⟨packed_iff.mpr r.input, Edge.tableAt_iff_words.mp r.out⟩

theorem packed_placed (l : Layout (window H w) b v m n) (d : Packed b C Y h t.mem)
    (a : Bounds w C Y h) (live : t.halted = false)
    (code : At P t.pc (rowsProgram t.pc)) (limit : t.pc+76 ≤ L) :
    ∃ z, Execution (window H w) L P t z b C Y h ∧ z.time ≤ t.time + bitCost H L v m n w ∧
      WordsAt z.mem b.out (zm (Matrix.of (values C Y h))) ∧
      ∀ k ≤ ticks v m n, ∀ y ∈ (run P k t).support, Packed b C Y h y.mem := by
  obtain ⟨z, ex, time, _⟩ := rows_bit_cost l (packed_iff.mp d) a live code limit
  exact ⟨z, ex, time, ex.output.words.2, fun k hk y hy => packed_iff.mpr (ex.inputs k hk y hy)⟩

structure Resident (b : Bases) (v m n w : ℕ) (s : Memory) : Prop where
  args : Args b v m n s
  matrix : RegionFits s b.matrix (m*n) w
  shift : RegionFits s b.shift n w
  rows : RegionFits s b.rows (v*n) w
  second : RegionFits s b.second m w

/-- There is no address for the unused first target. -/
def clearedView (s : Memory) (b : Bases) (m n : ℕ) (first : Fin m → ℤ) : Twice.Cleared m n :=
  ⟨tableView s b.matrix m n, first, rowView s b.second m⟩

theorem Resident.entry (r : Resident b v m n w s) (first : Fin m → ℤ) :
    Entry b (clearedView s b m n first) (tableView s b.rows v n) (rowView s b.shift n) s :=
  ⟨r.args, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem Resident.bounds (r : Resident b v m n w s) (first : Fin m → ℤ) :
    Bounds w (clearedView s b m n first) (tableView s b.rows v n) (rowView s b.shift n) :=
  ⟨r.matrix.rows, fun i => r.shift _ i.isLt, r.rows.rows, fun i => r.second _ i.isLt⟩

/-- Every output word is specified using only entry memory. -/
theorem from_memory (l : Layout (window H w) b v m n) (r : Resident b v m n w t.mem)
    (live : t.halted = false) (code : At P t.pc (rowsProgram t.pc)) (limit : t.pc+76 ≤ L) :
    ∃ z, Execution (window H w) L P t z b (clearedView t.mem b m n 0)
        (tableView t.mem b.rows v n) (rowView t.mem b.shift n) ∧
      z.time ≤ t.time + bitCost H L v m n w ∧
      ∀ (i : Fin v) (j : Fin m), z.mem (b.out+i.val*m+j.val) =
        (∑ k : Fin n, t.mem (b.matrix+j.val*n+k.val) *
          (2*t.mem (b.rows+i.val*n+k.val) + t.mem (b.shift+k.val))) - 2*t.mem (b.second+j.val) := by
  obtain ⟨z, ex, time, _⟩ := rows_bit_cost l (r.entry 0) (r.bounds 0) live code limit
  refine ⟨z, ex, time, ?_⟩
  intro i j
  rw [ex.output.out i j, values, Twice.Cleared.V', Twice.Cleared.image_eq]
  rfl

/-- Gap-free example layout in the order matrix, shift, Y, second, work, result. -/
def consecutive (p v m n : ℕ) : Bases :=
  let shift := p+m*n
  let rows := shift+n
  let second := rows+v*n
  let work := second+m
  ⟨p,shift,rows,second,work,work+n⟩

def footprint (v m n : ℕ) := m*n+n+v*n+m+n+v*m

theorem consecutive_layout {p : ℕ} (high : 256 < p) (count : v ≤ W.hi)
    (endpt : p+footprint v m n ≤ W.hi) : Layout W (consecutive p v m n) v m n := by
  unfold footprint at endpt
  refine ⟨count, ⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | apply Finset.disjoint_left.mpr
      intro i h1 h2
      simp only [payload, consecutive, Finset.mem_union, mem_rg] at h1 h2
      omega
    | simp only [consecutive]
      omega

#print axioms packed_placed
#print axioms from_memory
#print axioms consecutive_layout

end CVPRelease.OtherRows
