import CVP.GaussianGrowth
import CVP.ParityMassDiscrete
import CVP.GaussianRatio
import CVP.RankSchedule
import ExactCVP.ReleaseGridMatrix
import ExactCVP.ReleaseGridEncoding

/-!
# Preprocessing grid for cold and hot Gaussian widths

* `ordered_of_endpoints` uses only the two endpoint inequalities and a rank bound.
* `ordered_of_geometry` obtains them from separation and any bounded integral basis.
* `ordered_grid` and `ordered_dyadic` place the witnesses in a finite rational list.
* `matrix_grid_indices` specializes to the actual input lattice, with all geometric
  and dyadic data derived from the rational matrix.
* `cold_hot` uses the rank schedule. `ContainsPair.squared` gives the corresponding
  positive rational squared widths for the list and move-net calls.

Positions are numbered from zero. The computation returns every width. Only
the existence proof selects useful positions, without evaluating Gaussian sums.
-/

namespace CVPRelease.Grid

open CVP.GaussianMass CVP.ListCard CVP.Parameters

variable {m n a b : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)

/-- Random access to an unreduced rational width of the matrix grid. -/
def matrixWidth (i : ℕ) : Width :=
  width (seed n (denomBits m n (entryBits A))) n i

theorem matrixGrid_get {i : ℕ} (hi : i ≤ 2*n*matrixHeight m n (entryBits A)) :
    (matrixGrid A)[i]'(by rw [matrixGrid_length]; exact Nat.lt_succ_of_le hi) =
      matrixWidth A i :=
  grid_get _ hi

theorem matrixGrid_valid {q : Width} (hq : q ∈ matrixGrid A) :
    0 < q.1 ∧ 0 < q.2 ∧ 0 < value q :=
  grid_valid (by rw [seed_value]; positivity) hq

/-- Polynomial bound on both integers at every position of the computed list. -/
theorem matrixGrid_bits {q : Width} (hq : q ∈ matrixGrid A) :
    q.1.size ≤ storedBits n (matrixHeight m n (entryBits A)) ∧
    q.2.size ≤ storedBits n (matrixHeight m n (entryBits A)) :=
  grid_bits (by unfold matrixHeight height; omega) hq

/-- Both ends of the computed list meet the required Gaussian inequalities. -/
theorem matrix_grid_endpoints (hA : LinearIndependent ℚ A.col) (hn : 0 < n) :
    logRatio (groupOf A) (value (matrixWidth A 0)) < 1 ∧
    (n:ℝ) - 1 ≤ logRatio (groupOf A)
      (value (matrixWidth A (steps n (matrixHeight m n (entryBits A))))) := by
  obtain ⟨c, hc⟩ := matrix_coords A hA
  have basis : BasisBound (groupOf A) c (2 ^ (m + entryBits A)) := by
    intro j
    rw [hc]
    exact column_bound A j
  rw [matrixWidth, matrixWidth, width_value, width_value, scale_zero]
  exact grid_endpoints (groupOf A) c hn (by rw [seed_value]; positivity) (by positivity)
    (matrix_separated A) (seed_small _ _) (by positivity) basis (seed_covers ..)

/-- The Gaussian log ratio increases by less than one across each edge. -/
theorem matrix_grid_jump (hA : LinearIndependent ℚ A.col) (hn : 0 < n) (i : ℕ) :
    let g := fun k => logRatio (groupOf A) (value (matrixWidth A k))
    0 ≤ g (i+1) - g i ∧ g (i+1) - g i < 1 := by
  obtain ⟨c, _⟩ := matrix_coords A hA
  simp only [matrixWidth, width_value]
  exact grid_jump (groupOf A) hn (rank_of_coords _ c).le (by rw [seed_value]; positivity) i

/-- Ordered witnesses in the finite grid of a rectangular rational matrix.
Only column independence and the integer budget inequalities are assumed. -/
theorem matrix_grid_indices (hA : LinearIndependent ℚ A.col)
    (ha : 0 < a) (hab : a ≤ b) (fit : 17*b < n) :
    ∃ i j, i ≤ j ∧ j ≤ 2*n*matrixHeight m n (entryBits A) ∧
      matrixWidth A i ∈ matrixGrid A ∧ matrixWidth A j ∈ matrixGrid A ∧
      value (matrixWidth A i) ≤ value (matrixWidth A j) ∧
      Admissible (groupOf A) a (value (matrixWidth A i)) ∧
      Admissible (groupOf A) b (value (matrixWidth A j)) := by
  obtain ⟨i, j, hij, hj, pair⟩ := (containsPair_iff (groupOf A)).mp
    (matrix_grid_ordered A hA ha hab fit)
  exact ⟨i, j, hij, hj, mem_grid.mpr ⟨i, hij.trans hj, rfl⟩,
    mem_grid.mpr ⟨j, hj, rfl⟩, pair⟩

/-- The actual schedule separates the two bands, giving strictly ordered
positions and widths. The grid itself is independent of the schedule. -/
theorem cold_hot (hA : LinearIndependent ℚ A.col) {c : Schedule} (large : Large c n) :
    ∃ i j : Fin (matrixGrid A).length, i < j ∧
      value (matrixGrid A)[i] < value (matrixGrid A)[j] ∧
      Admissible (groupOf A) (cold c n) (value (matrixGrid A)[i]) ∧
      Admissible (groupOf A) (hot c n) (value (matrixGrid A)[j]) := by
  obtain ⟨sep, fit⟩ := large.grid
  obtain ⟨i, j, hij, le, lo, hi⟩ :=
    matrix_grid_ordered A hA large.cold_pos (by omega : cold c n ≤ hot c n) fit
  have strict : logRatio (groupOf A) (value (matrixGrid A)[i]) <
      logRatio (groupOf A) (value (matrixGrid A)[j]) :=
    lo.2.2.trans_lt ((show 17*(cold c n:ℝ) < 16*(hot c n:ℝ) by exact_mod_cast sep).trans_le hi.2.1)
  have lt := le.lt_of_ne (fun eq => strict.ne (congrArg (logRatio (groupOf A)) eq))
  exact ⟨i, j, hij.lt_of_ne (fun e => lt.ne (by rw [e])), lt, lo, hi⟩

/-- Rational variance parameters usable directly with the upstream square-root
interface. A fitting schedule and its cutoff supply all budget conditions. -/
theorem cold_hot_squared (hA : LinearIndependent ℚ A.col)
    {c : Schedule} {ρ δ : ℝ} (hc : Fits c ρ δ) (hn : cutoff c ≤ n) :
    ∃ (i j : Fin (squares (matrixGrid A)).length) (x y : ℚ), i ≤ j ∧
      x = ((squares (matrixGrid A))[i].1:ℚ) / (squares (matrixGrid A))[i].2 ∧
      y = ((squares (matrixGrid A))[j].1:ℚ) / (squares (matrixGrid A))[j].2 ∧
      0 < x ∧ x ≤ y ∧
      Admissible (groupOf A) (cold c n) (Real.sqrt (x:ℝ)) ∧
      Admissible (groupOf A) (hot c n) (Real.sqrt (y:ℝ)) := by
  have large := hc.large hn
  have sep := large.grid.1
  exact (matrix_grid_ordered A hA large.cold_pos (by omega : cold c n ≤ hot c n)
    large.grid.2).squared

end CVPRelease.Grid
