import ExactCVP.ReleaseShortBitsSVP

/-!
# Why the polynomial bound concerns bit lengths

An integer shear has a shortest point whose first coefficient has
magnitude 2 ^ s in an input of exactly 2 * s + 42 bits. Even for square
bases of rank two, no polynomial in wire length bounds the magnitudes
of all shortest tuples.
-/

namespace CVPRelease.ShortBits

open Spec CVPBase.Distance

/-- Every shear in the family has determinant one. -/
theorem shear_independent (k : ℕ) :
    LinearIndependent ℚ (!![1, (k : ℚ); 0, 1]).col := by
  apply Matrix.linearIndependent_cols_of_det_ne_zero
  simp [Matrix.det_fin_two_of]

private theorem shear_score (k : ℕ) (y : Coeff 2) :
    squared !![1, (k : ℚ); 0, 1] 0 y =
      ((y 0 + k * y 1 : ℤ) : ℚ) ^ 2 + (y 1 : ℚ) ^ 2 := by
  simp [squared, Fin.sum_univ_two]

/-- A valid shortest tuple even though another minimizer has tiny coefficients. -/
theorem shear_shortest (k : ℕ) : Shortest !![1, (k : ℚ); 0, 1] ![-(k : ℤ), 1] := by
  constructor
  · intro h
    have he := congrFun h 1
    simp at he
  intro y hy
  have unit (a : ℤ) (ha : a ≠ 0) : (1 : ℚ) ≤ (a : ℚ) ^ 2 := by
    rw [one_le_sq_iff_one_le_abs]
    exact_mod_cast Int.one_le_abs ha
  have val : squared !![1, (k : ℚ); 0, 1] 0 ![-(k : ℤ), 1] = 1 := by
    simp [shear_score]
  rw [val, shear_score]
  by_cases h : y 1 = 0
  · have h0 : y 0 ≠ 0 := by
      intro hz
      apply hy
      funext i
      fin_cases i
      · exact hz
      · exact h
    simpa [h] using unit _ h0
  exact (unit _ h).trans (le_add_of_nonneg_left (sq_nonneg _))

theorem shear_length (k : ℕ) : (svpBits !![1, (k : ℚ); 0, 1]).length = 2 * k.size + 40 := by
  have bits (k : ℕ) : Wire.fractionLength (k : ℚ) = 2 * k.size + 6 := by
    rw [Wire.fractionLength_eq]
    simp
    omega
  rw [Wire.svpBits_length]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, bits]
  norm_num [Wire.fractionLength_eq, show (2 : ℕ).size = 2 by decide]
  omega

/-- Exact length and magnitude in an exponential family of shortest answers. -/
theorem shear_family (s : ℕ) :
    ∃ (A : Basis 2 2) (z : Coeff 2), LinearIndependent ℚ A.col ∧ Shortest A z ∧
      (svpBits A).length = 2 * s + 42 ∧ (z 0).natAbs = 2 ^ s := by
  refine ⟨_, _, shear_independent (2 ^ s), shear_shortest _, ?_, by simp⟩
  rw [shear_length, Nat.size_pow]
  omega

private theorem exp_dominates (c d : ℕ) : ∃ s : ℕ, 1 ≤ s ∧ c * s ^ d < 2 ^ s := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt d
    (show (1 : ℝ) < 2 by norm_num)).const_mul (c : ℝ)
  rw [mul_zero] at h
  obtain ⟨s, hs, he⟩ := ((Filter.eventually_ge_atTop 1).and
    (h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))).exists
  change (c : ℝ) * (s ^ d / (2 : ℝ) ^ s) < 1 at he
  rw [← mul_div_assoc, div_lt_one (by positivity)] at he
  exact ⟨s, hs, by exact_mod_cast he⟩

private theorem eval_le (p : Polynomial ℕ) {l : ℕ} (hl : 1 ≤ l) :
    p.eval l ≤ p.eval 1 * l ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [one_pow, mul_one]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hl (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

/-- A polynomial bound on the value of the coefficient itself is impossible.
The uniform linear upper bound on its binary width has the right order. -/
theorem no_magnitude_polynomial (p : Polynomial ℕ) :
    ∃ (A : Basis 2 2) (z : Coeff 2), LinearIndependent ℚ A.col ∧ Shortest A z ∧
      p.eval (svpBits A).length < (z 0).natAbs := by
  obtain ⟨s, hs, h⟩ := exp_dominates (p.eval 1 * 44 ^ p.natDegree) p.natDegree
  obtain ⟨A, z, hA, hz, hl, hm⟩ := shear_family s
  refine ⟨A, z, hA, hz, ?_⟩
  rw [hl, hm]
  refine (eval_le p (by omega)).trans_lt (lt_of_le_of_lt ?_ h)
  rw [mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

end CVPRelease.ShortBits
