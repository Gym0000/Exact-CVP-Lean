module

public import CvprVendor.GDD26.Problem

@[expose] public section


/-! # Basic objects for rational ℓ∞-SVP

The ordinary finite Pi norm is the sup norm. Euclidean preprocessing uses the
separate `CvprFasterSVP.GDD26.norm` and must not be substituted for `infNorm` below.
No existence, probability or complexity theorem is assumed in this module.
-/

noncomputable section

namespace CvprLinfty

abbrev RationalBasis (n : ℕ) := Matrix (Fin n) (Fin n) ℚ

abbrev lattice {n : ℕ} (B : RationalBasis n) : Set (Fin n → ℚ) :=
  CvprFasterSVP.GDD26.lattice B

end CvprLinfty
