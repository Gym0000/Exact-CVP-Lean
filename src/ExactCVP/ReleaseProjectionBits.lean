import ExactCVP.ReleaseRationalChart
import ExactCVP.ReleaseShortBits
import ExactCVP.ReleaseSpineBits
import ExactCVP.ReleaseProjectionBitsChecks

/-!
# Uniform bit lengths for rational projections

For an independent rectangular basis and a rational target, `uniform`
bounds both reduced fields of every projected coordinate at every cut.
The same quartic bound holds for all Gram–Schmidt vectors and squared
lengths. No condition places the target in the column span.

With `b = (m * (n + 1) + 1) * B`, the bound is
`(n + 1)^2 + (n + 1) * (m + 2 * b) + 1 ≤ (m + n + B + 2)^4`.
`projectOff_suffix` identifies consecutive cuts with a single cut in
the original basis. Initialize `bounds` once, iterate `Bounds.suffix`
and read the current fields with `Bounds.inputs`.

The proof uses a single bordered determinant for a residual pairing.
A unit vector extracts a coordinate, and pairing with the target itself
gives the squared length. Both determinants are cleared using only the
original input denominators.
-/

namespace CVPRelease.ProjectionBits

open Spec Spine CVPBase RationalChart
open scoped Matrix

variable {m n B : ℕ} {A : Basis m n} {t : Fin m → ℚ}

/-- A simultaneous bit budget for the projected input and Gram–Schmidt data.
All cuts use the same polynomial in the original dimensions and field width. -/
theorem uniform (hA : LinearIndependent ℚ A.col)
    (ha : ∀ i j, Fits B (A i j)) (ht : ∀ i, Fits B (t i)) :
    (∀ k ≤ n,
      (∀ r, Fits (poly m n B) (projectOff A k t r)) ∧
      (∀ j r, Fits (poly m n B) (projectOff A k (A.col j) r)) ∧
      Fits (poly m n B) (projectOff A k t ⬝ᵥ projectOff A k t)) ∧
    (∀ j r, Fits (poly m n B) (rationalGS A j r)) ∧
    ∀ j, Fits (poly m n B) (gsLengthSq A j) := by
  have h := bounds hA ha ht
  exact ⟨fun k hk => ⟨h.target k hk, h.column k hk, h.normSq k hk⟩, h.gs, h.lengthSq⟩

-- The executable definitions and the chart implementations.
#print axioms Cleared
#print axioms detBits
#print axioms borderedGram
#print axioms inputBits
#print axioms poly
#print axioms suffixBasis
#print axioms RationalChart.projectOff
#print axioms RationalChart.Exact.gs
#print axioms RationalChart.Exact.lengthSq

-- Clearing, reduction and the two determinants.
#print axioms cleared_iff
#print axioms Cleared.mono
#print axioms Cleared.mul
#print axioms Cleared.sum
#print axioms Cleared.dot
#print axioms fits_of_cleared
#print axioms Cleared.det
#print axioms borderedGram_eq
#print axioms det_borderedGram
#print axioms detBits_mono
#print axioms cleared_borderedGram
#print axioms cleared_gram
#print axioms projectAway_dot_fits

-- The uniform bound on the mathematical quantities and the chart outputs.
#print axioms poly_eq
#print axioms poly_le_fourth
#print axioms denominator_bound
#print axioms cleared_of_fits
#print axioms common_scale
#print axioms Cleared.single
#print axioms projectOff_dot_fits_of_cleared
#print axioms projectOff_pairing
#print axioms projectOff_fits
#print axioms projectOff_col_fits
#print axioms projectOff_sq_fits
#print axioms rationalGS_eq_projectOff
#print axioms rationalGS_fits
#print axioms gsLengthSq_fits
#print axioms exact_gs_fits
#print axioms uniform

-- Recomputing on the suffix preserves the same budget.
#print axioms suffixBasis_col
#print axioms projectOff_col_zero
#print axioms suffix_prefixSpan
#print axioms projectOff_suffix
#print axioms rationalGS_suffix
#print axioms gsLengthSq_suffix
#print axioms suffix_independent
#print axioms bounds
#print axioms Bounds.inputs
#print axioms Bounds.suffix
#print axioms suffix_fits

end CVPRelease.ProjectionBits
