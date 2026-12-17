import ExactCVP.ReleaseRecursiveWidth
import ExactCVP.ReleasePrepared
import ExactCVP.ReleaseTotalWidthBoundary

/-!
# Total width on full-rank inputs

All bounds concern the unconditioned recursive constructor, including
calls made after unsuccessful adaptive preprocessing. The ordered columns
need only be linearly independent. All tapes, tables, encodings and
budgets below refer to the original programs.

* `all_paths` covers arbitrary fuel and rectangular inputs. `release`
  gives coefficient, payload, row and total request bounds at rank n.
* `positions` keeps both the actual post-cut rank and the uniform saving.
  `positions_from_input` also obtains the variance budget from the input.
* `shear_paths` accounts for the extra forest request. `raw_width` bounds
  every raw root at a retained position, including a zero initial cut.

These are size and fair-bit bounds. They make no running-time or success
claim about the driver.
-/

namespace CVPRelease.TotalWidth

open CVP.IntegerAveraging RecPlan CVPBase.Encoding
open RecursiveWidth (width width_le_polynomial rowCap increment forestBits
  Path bitCount build_support_iff)

/-- Exact rank-n release guarantee. The coefficient budget is independent
of confidence. Both the row count and the summed request bound retain the
actual dimension after the first cut. -/
theorem release {p n W : ℕ} {c : CVP.Parameters.Schedule}
    {A : Spec.Basis p n} {t : Fin p → ℚ} {v : ℚ}
    (ok : Regime.Valid c n) (hA : LinearIndependent ℚ A.col)
    (hv : 0 < v) (ha : ∀ i j, Spine.Fits W (A i j))
    (ht : ∀ i, Spine.Fits W (t i)) (hV : Spine.Fits W v) :
    let r := n-(Projector.step A v n).cut.val
    let U := width p n W
    U ≤ 72 * (p+n+W+1)^11 ∧
    ∀ b, ∀ ys ∈ (build fair n b A t v).support,
      ys.length ≤ rowCap n b r ∧ ys.Nodup ∧
      (∀ y ∈ ys, ∀ j, (y j).natAbs.size ≤ U ∧ (y j).natAbs < 2^U) ∧
      (∀ i : Fin ys.length, LevelBits.suffixWidth (TableRows.row ys i) ≤ U) ∧
      (encode (ys.flatMap List.ofFn)).length ≤ rowCap n b r * (r * (2*U+2)) ∧
      (∃ ts, Path n b (n+1) A t v ys ts) ∧
      ∀ ts, Path n b (n+1) A t v ys ts →
        ts.length ≤ r ∧ bitCount ts ≤ 2 * forestBits p n W b r ∧
          ∀ y ∈ ys, ∀ j, (y j).natAbs.size ≤ ts.length * increment p n W := by
  intro r U
  refine ⟨width_le_polynomial .., fun b ys hys => ?_⟩
  have bound := build_bounds ok le_rfl hA hv ha ht hV hys
  refine ⟨bound.length, bound.nodup, fun y hy j =>
    ⟨(bound.fits y hy).size j, bound.fits y hy j⟩,
    fun i => LevelBits.suffixWidth_le_iff.mpr (bound.row i),
    bound.payload, build_support_iff.mp hys, fun ts path => ?_⟩
  have chain := all_paths ok le_rfl hA hv ha ht hV path
  exact ⟨chain.calls, chain.total, fun y hy => (chain.table.fits y hy).size⟩

/-- Every position retained by the executable filter has a positive
variance and the advertised saving. The full release bounds hold at that
position, with a second total that is uniform in the retained position. -/
theorem positions {p n d W : ℕ} {c : CVP.Parameters.Schedule}
    {A : Spec.Basis p n} {t : Fin p → ℚ} {q : ℚ}
    (ok : Regime.Valid c n) (hA : LinearIndependent ℚ A.col)
    (ha : ∀ i j, Spine.Fits W (A i j)) (ht : ∀ i, Spine.Fits W (t i))
    (mem : q ∈ GridSolve.positions A d) (hQ : Spine.Fits W q) :
    let r := n-(Projector.step A q n).cut.val
    let U := width p n W
    0 < q ∧ r + 16*d ≤ n ∧ U ≤ 72 * (p+n+W+1)^11 ∧
    ∀ b, ∀ ys ∈ (build fair n b A t q).support,
      ys.length ≤ rowCap n b r ∧ ys.Nodup ∧
      (∀ y ∈ ys, ∀ j, (y j).natAbs.size ≤ U ∧ (y j).natAbs < 2^U) ∧
      (∀ i : Fin ys.length, LevelBits.suffixWidth (TableRows.row ys i) ≤ U) ∧
      (encode (ys.flatMap List.ofFn)).length ≤ rowCap n b r * (r * (2*U+2)) ∧
      (∃ ts, Path n b (n+1) A t q ys ts) ∧
      ∀ ts, Path n b (n+1) A t q ys ts →
        ts.length ≤ r ∧ bitCount ts ≤ 2 * forestBits p n W b r ∧
          bitCount ts ≤ 2 * forestBits p n W b (n-16*d) ∧
          ∀ y ∈ ys, ∀ j, (y j).natAbs.size ≤ ts.length * increment p n W := by
  intro r U
  obtain ⟨hq, saved⟩ := position_spec mem
  obtain ⟨poly, tables⟩ := release ok hA hq ha ht hQ
  refine ⟨hq, saved, poly, fun b ys hys => ?_⟩
  obtain ⟨len, distinct, mag, rows, payload, witness, paths⟩ := tables b ys hys
  refine ⟨len, distinct, mag, rows, payload, witness, fun ts path => ?_⟩
  obtain ⟨calls, total, sizes⟩ := paths ts path
  exact ⟨calls, total, total.trans (Nat.mul_le_mul_left _
    (RecursiveWidth.forestBits_mono (Nat.le_sub_of_add_le saved))), sizes⟩

-- Executable code and budgets.
#print axioms Pick.choose
#print axioms Pick.nextVariance
#print axioms Projector.squares
#print axioms Projector.step
#print axioms Projector.image
#print axioms RecursiveWidth.inputWidth
#print axioms RecursiveWidth.rowCap
#print axioms RecursiveWidth.markBits
#print axioms RecursiveWidth.width
#print axioms RecursiveWidth.increment
#print axioms RecursiveWidth.polynomial
#print axioms RecursiveWidth.forestBits
#print axioms RecursiveWidth.mark
#print axioms RecursiveWidth.request
#print axioms RecursiveWidth.onTape
#print axioms RecursiveWidth.bitCount
#print axioms RecPlan.emit
#print axioms RecPlan.grow
#print axioms RecPlan.build
#print axioms GridSolve.decode
#print axioms GridSolve.widths
#print axioms GridSolve.positions
#print axioms gridWidth
#print axioms shearBits
#print axioms RationalReader.width
#print axioms IntegerReverse.program
#print axioms IntegerTable.program
#print axioms TableRows.buildAt
#print axioms Shear.applyT
#print axioms SeriesRows.prepare
#print axioms Front.execute
#print axioms Forest.forest
#print axioms Forest.program
#print axioms GeneralForest.run
#print axioms ForestInput.raw

-- Projection, induction, public support and grid specialization.
#print axioms RecursiveWidth.Path
#print axioms RecursiveWidth.TableBounds
#print axioms RecursiveWidth.PathBounds
#print axioms RecursiveWidth.PathBounds.total_le
#print axioms RecursiveWidth.prepare_bounds
#print axioms index_bounds
#print axioms level_le
#print axioms variance_eq
#print axioms progress
#print axioms successor_fit
#print axioms window_fit
#print axioms routing_le
#print axioms mark_bounds
#print axioms forest_bounds
#print axioms append_bounds
#print axioms path_bounds
#print axioms all_paths
#print axioms grow_bounds
#print axioms build_rank_bounds
#print axioms build_bounds
#print axioms build_width
#print axioms build_polynomial
#print axioms from_input
#print axioms build_tapes
#print axioms release
#print axioms le_gridWidth
#print axioms gridWidth_mono
#print axioms gridWidth_le
#print axioms entryBits_le
#print axioms width_spec
#print axioms position_spec
#print axioms position_fit
#print axioms position_paths
#print axioms position_total_le
#print axioms position_build
#print axioms positions_from_input
#print axioms positions

-- The original-coordinate reader, root lists and actual driver.
#print axioms lift_le_polynomial
#print axioms shearBits_le
#print axioms shear_of_table
#print axioms shear_bounds
#print axioms shear_paths
#print axioms zero_cut_reader
#print axioms forest_support_iff
#print axioms program_bounds
#print axioms program_width
#print axioms general_bounds
#print axioms raw_bounds
#print axioms raw_width

-- Boundary certificates.
#print axioms impossible_saving
#print axioms tight_saving
#print axioms empty_grid
#print axioms longFirst
#print axioms longFirst_independent
#print axioms longFirst_not_reduced
#print axioms longFirst_failure
#print axioms longFirst_paths
#print axioms empty_result
#print axioms exhausted_path

end CVPRelease.TotalWidth
