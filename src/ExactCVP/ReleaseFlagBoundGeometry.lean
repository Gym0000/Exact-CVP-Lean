import ExactCVP.ReleaseFlagBoundRun

/-!
# Column lengths after the descending pass

A reduced column has one diagonal contribution and at most a quarter
of each earlier squared length. Stage zero uses the independent entry
estimate instead. Neither estimate recurs on current field widths.
-/

namespace CVPRelease.FlagBound

open Spec Spine CVPBase CVPBase.Distance
open Projector (squares)
open FlagStep (Changes run)
open CVP.FixedMoves (point norm_residual_sq)
open scoped Matrix

variable {m n B : ℕ} {A : Basis m n} {cs : Changes n}

/-- The exact triangular sum for a column, including zero GS directions. -/
theorem column_sq_eq (A : Basis m n) (j : Fin n) :
    A.col j ⬝ᵥ A.col j =
      gsLengthSq A j + ∑ i ∈ Finset.Iio j, gsCoeff A i j ^ 2 * gsLengthSq A i := by
  have diag : rationalGS A j ⬝ᵥ A.col j = gsLengthSq A j := by
    rw [dotProduct_comm, gsLengthSq, ProjectionBits.rationalGS_eq_projectOff,
      ProjectionBits.projectOff_pairing]
  have coeff (i : Fin n) :
      rationalGS A i ⬝ᵥ A.col j = gsCoeff A i j * gsLengthSq A i := by
    by_cases hi : gsLengthSq A i = 0
    · have hz : rationalGS A i = 0 := dotProduct_self_eq_zero.mp hi
      rw [hz, zero_dotProduct, hi, mul_zero]
    · rw [gsCoeff, gsCoordinate, div_mul_cancel₀ _ hi]
  have expansion := (eq_sub_iff_add_eq.mp (rationalGS_eq_sub_sum A j)).symm
  calc
    _ = (rationalGS A j + ∑ i ∈ Finset.Iio j, gsCoeff A i j • rationalGS A i) ⬝ᵥ A.col j :=
      congrArg (fun x => x ⬝ᵥ A.col j) expansion
    _ = _ := by
      rw [add_dotProduct, diag, sum_dotProduct]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_dotProduct, smul_eq_mul, coeff, sq, mul_assoc]

/-- A sharp bound as a function of the column index. -/
theorem reduced_column_sq_le (hs : IsSizeReduced A) {q : ℚ}
    (hg : ∀ i, squares A i ≤ q) (j : Fin n) :
    A.col j ⬝ᵥ A.col j ≤ (1 + (j.val : ℚ) / 4) * q := by
  simp only [Projector.squares_eq] at hg
  rw [column_sq_eq]
  calc
    _ ≤ q + ∑ _i ∈ Finset.Iio j, (1 / 2 : ℚ) ^ 2 * q := by
      refine add_le_add (hg j) (Finset.sum_le_sum fun i hi => ?_)
      have hc : gsCoeff A i j ^ 2 ≤ (1 / 2 : ℚ) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hs i j (Finset.mem_Iio.mp hi)) 2
      exact mul_le_mul hc (hg i) (gsLengthSq_nonneg A i) (sq_nonneg _)
    _ = _ := by
      rw [Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]
      ring

theorem input_column_sq_le (ha : ∀ r j, Fits B (A r j)) (j : Fin n) :
    A.col j ⬝ᵥ A.col j ≤ (m : ℚ) * ((2 : ℚ) ^ B) ^ 2 := by
  calc
    _ ≤ ∑ _r : Fin m, ((2 : ℚ) ^ B) ^ 2 := by
      apply Finset.sum_le_sum
      intro r _
      change A r j * A r j ≤ _
      rw [← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((ShortBits.rat_abs_le _).trans
        (pow_le_pow_right₀ (by norm_num) (ha r j).size.1)) 2
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The same bound holds at every cut, with no dimension factor per step. -/
theorem Accepted.gs_bound (h : Accepted A cs) (ha : ∀ r j, Fits B (A r j))
    (k : ℕ) (i : Fin n) :
    squares (run A cs k).basis i ≤ (m : ℚ) * ((2 : ℚ) ^ B) ^ 2 := by
  apply h.squares_le _ k i
  intro j
  rw [Projector.squares_eq]
  exact (gsLengthSq_le_col A j).trans (input_column_sq_le ha j)

/-- A dyadic radius exponent for all columns, including the input. -/
def radius (m n B : ℕ) : ℕ := n + m + B

theorem radius_sq (m n B : ℕ) :
    (1 + (n : ℚ) / 4) * (m * ((2 : ℚ) ^ B) ^ 2) ≤ ((2 : ℚ) ^ radius m n B) ^ 2 := by
  have hin (k : ℕ) : (k : ℚ) + 1 ≤ ((2 : ℚ) ^ k) ^ 2 := by
    have hk : (k : ℚ) + 1 ≤ (2 : ℚ) ^ k := by
      exact_mod_cast (show k + 1 ≤ 2 ^ k from Nat.lt_two_pow_self)
    exact hk.trans (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide))
  rw [radius, pow_add, pow_add, mul_pow, mul_pow, mul_assoc]
  exact mul_le_mul (by linarith [hin n])
    (mul_le_mul_of_nonneg_right (by linarith [hin m]) (sq_nonneg _)) (by positivity)
    (sq_nonneg _)

/-- The original basis may be arbitrarily far from size reduced. -/
theorem Accepted.column_sq (h : Accepted A cs) (ha : ∀ r j, Fits B (A r j))
    (k : ℕ) (j : Fin n) :
    (run A cs k).basis.col j ⬝ᵥ (run A cs k).basis.col j ≤ ((2 : ℚ) ^ radius m n B) ^ 2 := by
  refine le_trans ?_ (radius_sq m n B)
  by_cases hk : k = 0
  · rw [hk, FlagStep.run_zero]
    exact (input_column_sq_le ha j).trans (le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_right (by positivity)))
  · refine (reduced_column_sq_le (run_sizeReduced A cs (Nat.pos_of_ne_zero hk))
      (h.gs_bound ha k) j).trans ?_
    have hn : (j.val : ℚ) ≤ n := by exact_mod_cast j.isLt.le
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- A carried column, evaluated on the *original* basis, is exactly the
corresponding reduced column. -/
theorem change_column (A : Basis m n) (cs : Changes n) (k : ℕ) (j : Fin n) :
    latticeMap A ((run A cs k).change.col j) = (run A cs k).basis.col j := by
  rw [FlagStep.run_coordinates]
  rfl

theorem point_norm_le {z : Coeff n} {u : ℕ} (hz : squared A 0 z ≤ ((2 : ℚ) ^ u) ^ 2) :
    ‖point A z‖ ≤ (2 : ℝ) ^ u := by
  rw [← ShortBits.residual_at_origin, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
    norm_residual_sq]
  exact_mod_cast hz

/-- An actual Euclidean norm bound for every accumulated column. -/
theorem Accepted.column_norm (h : Accepted A cs) (ha : ∀ r j, Fits B (A r j))
    (k : ℕ) (j : Fin n) :
    ‖point A ((run A cs k).change.col j)‖ ≤ (2 : ℝ) ^ radius m n B := by
  apply point_norm_le
  rw [FlagStep.score_eq_dot, change_column]
  exact h.column_sq ha k j

theorem Accepted.entry_abs (h : Accepted A cs) (ha : ∀ r j, Fits B (A r j))
    (k : ℕ) (r : Fin m) (j : Fin n) :
    |(run A cs k).basis r j| ≤ (2 : ℚ) ^ radius m n B := by
  have hp : ‖point A ((run A cs k).change.col j)‖ ≤ (((2 : ℚ) ^ radius m n B : ℚ) : ℝ) := by
    push_cast
    exact h.column_norm ha k j
  have he := ShortBits.image_abs_le A hp r
  change |latticeMap A ((run A cs k).change.col j) r| ≤ _ at he
  rw [change_column] at he
  exact he

/-- The original wire pays for the inverse-coordinate estimate exactly once. -/
theorem Accepted.change_size (h : Accepted A cs) (hA : LinearIndependent ℚ A.col)
    (ha : ∀ r j, Fits B (A r j)) (k : ℕ) (i j : Fin n) :
    ((run A cs k).change i j).natAbs.size ≤ (svpBits A).length / 2 + radius m n B :=
  ShortBits.point_size_le A hA (h.column_norm ha k j) i

end CVPRelease.FlagBound
