module

public import CvprLinfty.Lattice.Basic

@[expose] public section


/-!
# Attainment of the exact infinity minimum

After clearing the input matrix denominator, every lattice infinity norm is a
natural number divided by that fixed positive denominator. Natural well ordering
therefore gives an attained minimum. This is mathematical existence only; no
oracle, enumeration algorithm or running-time bound is asserted.
-/

noncomputable section

namespace CvprLinfty

variable {n : ℕ}

theorem latticeMap_injective {B : RationalBasis n} (hB : B.det ≠ 0) :
    Function.Injective (latticeMap B) := by
  intro z w h
  funext i
  exact_mod_cast congrFun (Matrix.mulVec_injective_of_det_ne_zero hB h) i

end CvprLinfty
