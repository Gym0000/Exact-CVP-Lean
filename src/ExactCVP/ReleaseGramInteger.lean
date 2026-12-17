import ExactCVP.ReleaseGramCore
import ExactCVP.ReleaseGramIntegerChecks

/-!
# Correctness of fraction-free integer Gram–Schmidt

* `run_spec` identifies the exact integer determinant and every column at a cut.
* `run_step_spec` gives the divisibility, product identity and quotient of
  every executed division, together with preservation through the pivot.
* `run_ratios` and `run_outputs` recover the rational Gram–Schmidt data.
* `run_bounded`, `run_work` and `run_output_width` bound all cuts using the
  original input width.

The target is arbitrary. At the full cut its stored value is zero precisely
when it lies in the rational column span, by `full_target_zero_iff`.
-/

namespace CVPRelease.GramInteger

open GramCore CVPBase RationalChart
open scoped Matrix

variable {m n k : ℕ} {A : Data m n}

/-- The common scale is exactly the integer prefix Gram determinant.
Previously consumed columns retain the scale of their own pivot cut. -/
theorem run_spec (hA : LinearIndependent ℚ (basis A).col) (t : Column m) (hk : k ≤ n) :
    let s := run A t k
    let C := prefixCols A hk
    let d := (Cᵀ * C).det
    0 < d ∧ s.denom = d ∧
    (∀ j : Fin n, k ≤ j.val →
      GramCore.cast (s.cols j) = (d : ℚ) • projectOff (basis A) k ((basis A).col j)) ∧
    GramCore.cast s.target = (d : ℚ) • projectOff (basis A) k (GramCore.cast t) ∧
    ∀ j : Fin n, j.val < k →
      s.cols j = (run A t j.val).cols j ∧
      GramCore.cast (s.cols j) =
        prefixGramDet (basis A) j.val j.isLt.le • rationalGS (basis A) j := by
  have h := run_correct hA t hk
  refine ⟨prefix_det_pos hA hk, h.denom_int, ?_, ?_, fun j hj =>
    ⟨run_frozen A t le_rfl hj.le, (h.frozen j hj).pivot⟩⟩
  · intro j hj
    rw [cast_prefix_det, basis_col]
    exact h.cols j hj
  · rw [cast_prefix_det]
    exact h.target

/-- In integer coordinates all the stored values are explicit bordered
determinants. The effective cut for column `j` is `min k j.val`. -/
theorem run_minors (hA : LinearIndependent ℚ (basis A).col) (t : Column m) (hk : k ≤ n) :
    (∀ j r, (run A t k).cols j r =
      (border A ((min_le_left k j.val).trans hk) (Pi.single r 1) (A j)).det) ∧
    ∀ r, (run A t k).target r = (border A hk (Pi.single r 1) t).det := by
  have h := run_correct hA t hk
  refine ⟨fun j r => ?_, h.target.minor hA⟩
  have hs : (run A t k).cols j = (run A t (min k j.val)).cols j := by
    rcases le_total k j.val with hj | hj
    · rw [min_eq_left hj]
    · rw [min_eq_right hj]
      exact run_frozen A t le_rfl hj
  rw [hs]
  have hc := run_correct hA t ((min_le_left k j.val).trans hk)
  exact (hc.cols j (min_le_right _ _)).minor hA r

/-- Every division across one actual transition, stated with the original
column or target in the dot product. The saved value is the exact quotient. -/
theorem run_step_spec (hA : LinearIndependent ℚ (basis A).col) (t : Column m) (i : Fin n) :
    let s := run A t i.val
    let s' := run A t (i.val + 1)
    let v := s.cols i
    let e := dot v (A i)
    let C := prefixCols A i.isLt
    0 < s.denom ∧ 0 < e ∧ s'.denom = e ∧ e = (Cᵀ * C).det ∧
    (∀ j, j ≤ i → s'.cols j = s.cols j) ∧
    (∀ j, i < j → ∀ r,
      let a := e * s.cols j r - dot v (A j) * v r
      s.denom ∣ a ∧ a = s.denom * s'.cols j r ∧ a / s.denom = s'.cols j r) ∧
    ∀ r, let a := e * s.target r - dot v t * v r
         s.denom ∣ a ∧ a = s.denom * s'.target r ∧ a / s.denom = s'.target r := by
  have h := run_correct hA t i.isLt.le
  have hv := h.cols i le_rfl
  have hs := run_step_exact hA t i
  refine ⟨h.positive hA, hv.diagonal_pos hA, hs.pivot, hv.diagonal_int, hs.preserve,
    fun j hj r => ?_, fun r => ?_⟩
  · have hc := hs.cols j hj
    rw [hs.pivot] at hc
    exact ⟨hc.dvd r, hc.numerator r, hc.quotient r⟩
  · have ht := hs.target
    rw [hs.pivot] at ht
    exact ⟨ht.dvd r, ht.numerator r, ht.quotient r⟩

-- Executable input, update, readout and budget definitions.
#print axioms GramCore.Column
#print axioms GramCore.Data
#print axioms GramCore.Table
#print axioms GramCore.dot
#print axioms GramCore.blend
#print axioms GramCore.project
#print axioms GramCore.step
#print axioms GramCore.run
#print axioms GramCore.basis
#print axioms GramCore.cast
#print axioms prefixCols
#print axioms border
#print axioms unscale
#print axioms scale
#print axioms gsVector
#print axioms lengthSq
#print axioms coordinate
#print axioms storeBits
#print axioms workBits

-- Logical specifications.
#print axioms Scaled
#print axioms ExactUpdate
#print axioms Correct
#print axioms ExactStep
#print axioms Bounded
#print axioms BlendBound

-- Determinants, geometric identities and integer witnesses.
#print axioms cast_apply
#print axioms cast_injective
#print axioms cast_prefix_det
#print axioms prefix_det_zero
#print axioms cast_border_det
#print axioms prefix_pos
#print axioms prefix_det_pos
#print axioms border_det_eq
#print axioms border_unit
#print axioms exists_scaled
#print axioms projectOff_sum
#print axioms projectOff_succ
#print axioms Scaled.zero
#print axioms Scaled.unique
#print axioms Scaled.apply
#print axioms Scaled.minor
#print axioms Scaled.dot_minor
#print axioms Scaled.pivot
#print axioms Scaled.diagonal
#print axioms Scaled.diagonal_int
#print axioms Scaled.diagonal_pos
#print axioms length_ratio
#print axioms Scaled.dot_eq_mul_coordinate
#print axioms Scaled.coordinate
#print axioms Scaled.coeff

-- Exact division and the complete table.
#print axioms ExactUpdate.dvd
#print axioms ExactUpdate.remainder
#print axioms ExactUpdate.quotient
#print axioms ExactUpdate.project_eq
#print axioms Scaled.cross_mul
#print axioms Scaled.update
#print axioms Scaled.blend_minor
#print axioms Correct.denom_int
#print axioms Correct.positive
#print axioms Correct.zero
#print axioms step_preserve
#print axioms step_later
#print axioms Correct.advance
#print axioms run_correct
#print axioms run_step_exact
#print axioms run_frozen
#print axioms run_stable
#print axioms run_spec
#print axioms run_minors
#print axioms run_step_spec

-- Recovered data, magnitude bounds and endpoint checks.
#print axioms Scaled.unscale_eq
#print axioms Correct.pivot
#print axioms Correct.scale_eq
#print axioms Correct.scale_current
#print axioms Correct.gsVector_eq
#print axioms Correct.lengthSq_eq
#print axioms Correct.coordinate_eq
#print axioms run_ratios
#print axioms run_outputs
#print axioms storeBits_eq
#print axioms workBits_le
#print axioms cleared_int_iff
#print axioms size_of_cleared
#print axioms cleared_input
#print axioms cleared_prefix
#print axioms cleared_border
#print axioms Correct.denom_size
#print axioms Scaled.size
#print axioms Scaled.dot_size
#print axioms Scaled.partial_size
#print axioms Correct.col_cut
#print axioms Correct.bounded
#print axioms run_bounded
#print axioms mul_size
#print axioms ExactUpdate.work
#print axioms run_work
#print axioms div_fits
#print axioms run_output_width
#print axioms run_projection_width
#print axioms no_columns
#print axioms empty_case
#print axioms cast_zero_iff
#print axioms target_zero_iff
#print axioms full_target_zero_iff
#print axioms pivot_as_target
#print axioms rectangular_values
#print axioms signed_divisions
#print axioms rectangular_readout
#print axioms outside_span
#print axioms decreasing_scale

end CVPRelease.GramInteger
