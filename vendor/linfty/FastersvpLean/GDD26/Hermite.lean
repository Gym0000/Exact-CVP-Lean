module

public import FastersvpLean.GDD26.Problem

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

namespace FasterSVP.GDD26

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

end FasterSVP.GDD26
