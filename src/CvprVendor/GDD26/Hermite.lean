module

public import CvprVendor.GDD26.Problem

@[expose] public section


/-!
# Hermite's bound and denominator clearing (GDD26, Appendix A.4)

## Modelling notes

We use the rational column lattices, real Euclidean lengths, Gram determinants,
and supremum defining Hermite's constant from `Problem`. Scalar multiplication
of a lattice means the pointwise image of its set of rational vectors. Positive
rational scalars include the positive integer denominator used in Appendix A.4.
The paper's unnumbered algebraic steps are cited by their containing statement,
Proposition 3.2, proof in Appendix A.4.
For Minkowski's theorem we embed the rational basis columns into `Fin n → ℝ`
and use their integer span with product Lebesgue measure. The compact cube
variant gives an exact bound directly. Integer basis coordinates recover a
rational lattice vector, whose Euclidean length is bounded by summing the
squares of its coordinates.
-/

noncomputable section

namespace CvprFasterSVP.GDD26

variable {m d n : ℕ}

/-- **Proposition 3.2, proof in Appendix A.4:** "Clear one common positive denominator in πD to obtain the integer input
required by ALNS20." The least common multiple of all entry denominators. -/
def denLcm (A : Matrix (Fin m) (Fin d) ℚ) : ℕ := A.den

/-- **Proposition 3.2, proof in Appendix A.4:** "Clear one common positive denominator in πD to obtain the integer input
required by ALNS20." -/
theorem denLcm_pos (A : Matrix (Fin m) (Fin d) ℚ) : 0 < denLcm A :=
  Nat.pos_of_ne_zero A.den_ne_zero

open scoped Pointwise

/-- **Proposition 3.2, proof in Appendix A.4:** "This preserves length ratios and coefficients".
The exact squared lengths scale by the square of the common denominator. -/
theorem normSq_smul (D : ℚ) (v : Fin m → ℚ) :
    normSq (D • v) = D ^ 2 * normSq v := by
  simp only [normSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

/-- **Proposition 3.2, proof in Appendix A.4:** "Clear one common positive denominator in πD
to obtain the integer input required by ALNS20. This preserves length ratios and coefficients". -/
theorem norm_smul (D : ℚ) (hD : 0 ≤ D) (v : Fin m → ℚ) :
    norm (D • v) = (D : ℝ) * norm v := by
  simp only [norm, normSq_smul, Rat.cast_mul, Rat.cast_pow]
  rw [Real.sqrt_mul (sq_nonneg (D : ℝ)), Real.sqrt_sq_eq_abs,
    abs_of_nonneg (show (0 : ℝ) ≤ D by exact_mod_cast hD)]

/-- **Proposition 3.2, proof in Appendix A.4:** "This preserves length ratios and coefficients".
In particular the infimum of the nonnegative lengths is nonnegative. -/
theorem lambda1_nonneg (A : Matrix (Fin m) (Fin d) ℚ) : 0 ≤ lambda1 A := by
  apply Real.sInf_nonneg
  rintro r ⟨v, hv, hv0, rfl⟩
  exact Real.sqrt_nonneg _

end CvprFasterSVP.GDD26
