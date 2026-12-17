import ExactCVP.ReleaseShortBitsSize

/-!
# All shortest replies fit a quadratic cap

The norm of a shortest point is bounded by the norm of any input column.
The optimality comparison is exactly the rational one in the wire specification.
-/

namespace CVPRelease.ShortBits

open Spec CVP.FixedMoves CVPBase.Distance

variable {m n : ℕ} (A : Basis m n)

/-- Uniform bounds on the coordinates of a Euclidean vector give a
dyadic bound on its norm, also in dimension zero. -/
theorem norm_le_dyadic {b : ℕ} (x : Ambient m) (h : ∀ i, |x i| ≤ 2 ^ b) :
    ‖x‖ ≤ (2 : ℝ) ^ (m + b) := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq]
  have hs (i : Fin m) : x i ^ 2 ≤ ((2 : ℝ) ^ b) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hs i)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_add, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hm : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  exact hm.trans (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide))

/-- Compare Euclidean residuals directly using the rational scores. -/
theorem residual_le_of_squared {t : Fin m → ℚ} {z y : Coeff n}
    (h : squared A t z ≤ squared A t y) :
    ‖residual A t z‖ ≤ ‖residual A t y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_residual_sq, norm_residual_sq]
  exact_mod_cast h

theorem residual_at_origin (z : Coeff n) : residual A 0 z = point A z := by
  simp [CVP.FixedMoves.residual]
  rfl

/-- The squared-score formulation of the ball hypothesis also suffices. -/
theorem size_le_of_squared (hA : LinearIndependent ℚ A.col) {z : Coeff n} {u : ℕ}
    (hz : squared A 0 z ≤ ((2 : ℚ) ^ u) ^ 2) (j : Fin n) :
    (z j).natAbs.size ≤ (svpBits A).length / 2 + u := by
  apply point_size_le A hA _ j
  rw [← residual_at_origin, ← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_residual_sq]
  exact_mod_cast hz

/-- A unit coefficient vector is an admissible SVP competitor at every column. -/
theorem shortest_le_column {z : Coeff n} (hz : Shortest A z) (j : Fin n) :
    ‖point A z‖ ≤ ‖point A (Pi.single j 1)‖ := by
  rw [← residual_at_origin, ← residual_at_origin]
  exact residual_le_of_squared A (hz.2 _ (Pi.single_ne_zero_iff.mpr one_ne_zero))

/-- The dimension and the numerator budget of any one column fit
in half the encoded basis length. -/
theorem column_cost (j : Fin n) : m + colBits A j ≤ (svpBits A).length / 2 := by
  have hm : m ≤ m * n := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left m (show 1 ≤ n from j.pos)
  have hb : colBits A j ≤ numBits A := by
    rw [numBits_eq]
    exact Finset.single_le_sum (f := colBits A) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  rw [svp_length_eq]
  omega

theorem column_norm_budget (j : Fin n) :
    ‖point A (Pi.single j 1)‖ ≤ (2 : ℝ) ^ (m + colBits A j) := by
  apply norm_le_dyadic
  intro i
  rw [Grid.point_single]
  exact_mod_cast entry_le_col A i j

theorem column_norm_le (j : Fin n) :
    ‖point A (Pi.single j 1)‖ ≤ (2 : ℝ) ^ ((svpBits A).length / 2) :=
  (column_norm_budget A j).trans (pow_le_pow_right₀ (by norm_num) (column_cost A j))

/-- Nonzeroness in the definition of shortest supplies a column even
when positivity of the rank is not given separately. -/
theorem shortest_norm_le {z : Coeff n} (hz : Shortest A z) :
    ‖point A z‖ ≤ (2 : ℝ) ^ ((svpBits A).length / 2) := by
  obtain ⟨j, _⟩ := Function.ne_iff.mp hz.1
  exact (shortest_le_column A hz j).trans (column_norm_le A j)

/-- The entire signed field fits in the basis length. Compare against
column j itself, whose budget is available in Cramer's numerator. -/
theorem shortest_field_le (hA : LinearIndependent ℚ A.col) {z : Coeff n}
    (hz : Shortest A z) (j : Fin n) :
    2 * (z j).natAbs.size + 2 ≤ (svpBits A).length := by
  have hn := (shortest_le_column A hz j).trans (column_norm_budget A j)
  rw [Nat.add_comm m] at hn
  have h := point_size_le_column A hA j hn
  have hs := Nat.mul_le_mul_right n (rank_le_rows A hA)
  have hm : m ≤ m * n := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left m j.pos
  rw [basisExponent] at h
  rw [svp_length_eq]
  omega

/-- The magnitude needs at most half the basis length. -/
theorem shortest_size_le (hA : LinearIndependent ℚ A.col) {z : Coeff n}
    (hz : Shortest A z) (j : Fin n) :
    (z j).natAbs.size ≤ (svpBits A).length / 2 := by
  have := shortest_field_le A hA hz j
  omega

/-- Strict cutoff for a single integer coefficient, independent of tie breaking. -/
theorem shortest_abs_lt (hA : LinearIndependent ℚ A.col) {z : Coeff n}
    (hz : Shortest A z) (j : Fin n) :
    (z j).natAbs < 2 ^ ((svpBits A).length / 2) :=
  Nat.size_le.mp (shortest_size_le A hA hz j)

/-- A rank-sensitive bound for the successful reply. -/
theorem shortest_answer_length_rank (hA : LinearIndependent ℚ A.col) {z : Coeff n}
    (hz : Shortest A z) :
    (answer z).length ≤ n * (svpBits A).length + 1 :=
  answer_length_of_fields (shortest_field_le A hA hz)

/-- Uniform bound for the entire tagged SVP answer, including all field overhead. -/
theorem shortest_answer_length (hA : LinearIndependent ℚ A.col) {z : Coeff n}
    (hz : Shortest A z) :
    (answer z).length ≤ cap (svpBits A).length :=
  (shortest_answer_length_rank A hA hz).trans (rank_length_le_cap (rank_cost A hA))

end CVPRelease.ShortBits
