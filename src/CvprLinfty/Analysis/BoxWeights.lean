module

public import CvprLinfty.Lattice.Basic

@[expose] public section


/-!
# The box Fourier weight and the actual dual column lattice

The manuscript uses `sin (π t) / (π t)`, with value one at zero.  In particular
its sinc is not Mathlib's unnormalised `Real.sinc`.  Every lattice in this file
is a view of the public rational column lattice; no new lattice representation
is introduced.
-/

noncomputable section

namespace CvprLinfty.Analysis

open scoped BigOperators

variable {n : ℕ}

/-- Inverse transpose, appropriate for the public **column** convention `B ℤⁿ`. -/
def dualBasis (B : RationalBasis n) : RationalBasis n := B⁻¹.transpose

theorem dualBasis_det_ne_zero {B : RationalBasis n} (hB : B.det ≠ 0) :
    (dualBasis B).det ≠ 0 := by
  simp [dualBasis, Matrix.det_nonsing_inv, hB]

theorem transpose_mul_dualBasis (B : RationalBasis n) (hB : B.det ≠ 0) :
    B.transpose * dualBasis B = 1 := by
  rw [dualBasis, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul B
    (isUnit_iff_ne_zero.mpr hB), Matrix.transpose_one]

end CvprLinfty.Analysis
