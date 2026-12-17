module

public import GDD.Gaussian.Poisson

/-!
# Theta bounds from Poisson summation

The center maximizes Gaussian mass among all translates. The nonzero dual mass
controls the relative deviation from `tⁿ / det Γ`, uniformly in the translate.
-/

public section

namespace GDD.Gaussian

open GDD.Lattice
open scoped Real InnerProductSpace

variable {n : ℕ} (Γ : Submodule ℤ (E n))

/-- Dual Gaussian mass at reciprocal width with the zero frequency removed. -/
noncomputable def dualTail (s : ℝ) : ℝ :=
  ∑' y : {y : dual Γ // y ≠ 0}, dualWeight s (y.1 : E n)

lemma dualTail_eq_tsum (s : ℝ) :
    dualTail Γ s = ∑' y : {y : dual Γ // y ≠ 0}, dualWeight s (y.1 : E n) := by
  unfold dualTail
  rfl

lemma dualTail_eq_rhoSet (s : ℝ) :
    dualTail Γ s = rhoSet s⁻¹ ((dual Γ : Set (E n)) \ {0}) := by
  let e : {y : dual Γ // y ≠ 0} ≃ ↥((dual Γ : Set (E n)) \ {0}) :=
    { toFun := fun y ↦ ⟨y.1, y.1.2, by simpa using y.2⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, by simpa using y.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [dualTail_eq_tsum, rhoSet_eq_tsum, ← e.tsum_eq]
  exact tsum_congr fun y ↦ dualWeight_eq_rho_inv s (y.1 : E n)

lemma dualTail_nonneg (s : ℝ) : 0 ≤ dualTail Γ s := by
  rw [dualTail_eq_tsum]
  exact tsum_nonneg fun _ ↦ dualWeight_nonneg _

variable [DiscreteTopology Γ] [IsZLattice ℝ Γ]

theorem summable_dualTail {s : ℝ} (hs : 0 < s) :
    Summable fun y : {y : dual Γ // y ≠ 0} ↦ dualWeight s (y.1 : E n) :=
  (summable_dualWeight Γ hs).subtype _

private lemma summable_dualCos {t : ℝ} (ht : 0 < t) (a : E n) :
    Summable fun y : dual Γ ↦ dualWeight t (y : E n) * Real.cos (2 * π * ⟪(y : E n), a⟫_ℝ) :=
  (summable_dualWeight Γ ht).of_norm_bounded fun y ↦ by
    rw [norm_mul, Real.norm_eq_abs (Real.cos _), Real.norm_of_nonneg (dualWeight_nonneg _)]
    exact mul_le_of_le_one_right (dualWeight_nonneg _) (Real.abs_cos_le_one _)

omit [DiscreteTopology Γ] [IsZLattice ℝ Γ] in
private lemma tsum_split_zero (f : dual Γ → ℝ) (hf : Summable f) :
    (∑' y, f y) = f 0 + ∑' y : {y : dual Γ // y ≠ 0}, f y := by
  classical
  rw [hf.tsum_eq_add_tsum_ite 0]
  congr 1
  calc
    _ = ∑' y, ({i : dual Γ | i ≠ 0} : Set (dual Γ)).indicator f y := by
      exact tsum_congr fun y ↦ by by_cases hy : y = 0 <;> simp [hy]
    _ = _ := (tsum_subtype {y : dual Γ | y ≠ 0} f).symm

/-- The cosine series differs from its zero-frequency term by at most the dual tail. -/
lemma abs_dualCos_sub_one_le {t : ℝ} (ht : 0 < t) (a : E n) :
    |(∑' y : dual Γ, dualWeight t (y : E n) * Real.cos (2 * π * ⟪(y : E n), a⟫_ℝ)) - 1| ≤
      dualTail Γ t := by
  let f : dual Γ → ℝ := fun y ↦ dualWeight t (y : E n) * Real.cos (2 * π * ⟪(y : E n), a⟫_ℝ)
  change |(∑' y, f y) - 1| ≤ dualTail Γ t
  have hf := summable_dualCos Γ ht a
  rw [tsum_split_zero Γ f hf]
  have hzero : f 0 = 1 := by simp [f]
  rw [hzero, add_sub_cancel_left, dualTail_eq_tsum, ← Real.norm_eq_abs]
  have htail : Summable fun y : {y : dual Γ // y ≠ 0} ↦ f y := hf.subtype _
  refine (norm_tsum_le_tsum_norm htail.norm).trans ?_
  refine htail.norm.tsum_le_tsum (fun y ↦ ?_) (summable_dualTail Γ ht)
  dsimp only [f]
  rw [norm_mul, Real.norm_eq_abs (Real.cos _), Real.norm_of_nonneg (dualWeight_nonneg _)]
  exact mul_le_of_le_one_right (dualWeight_nonneg _) (Real.abs_cos_le_one _)

/-- Uniform upper bound in terms of the actual nonzero dual mass. -/
theorem theta_upper {t : ℝ} (ht : 0 < t) (a : E n) :
    theta Γ t a ≤ (1 + dualTail Γ t) * volumeFactor Γ t := by
  rw [poisson_shifted_cos Γ ht a, mul_comm (1 + dualTail Γ t)]
  refine mul_le_mul_of_nonneg_left ?_ (volumeFactor_pos Γ ht).le
  linarith only [(abs_le.mp (abs_dualCos_sub_one_le Γ ht a)).2]

/-- Uniform lower bound in terms of the actual nonzero dual mass. -/
theorem theta_lower {t : ℝ} (ht : 0 < t) (a : E n) :
    (1 - dualTail Γ t) * volumeFactor Γ t ≤ theta Γ t a := by
  rw [poisson_shifted_cos Γ ht a, mul_comm (1 - dualTail Γ t)]
  refine mul_le_mul_of_nonneg_left ?_ (volumeFactor_pos Γ ht).le
  linarith only [(abs_le.mp (abs_dualCos_sub_one_le Γ ht a)).1]

/-- An upper bound on the nonzero dual mass is a relative error for every translate. -/
theorem theta_bounds_of_dualTail_le {t ε : ℝ} (ht : 0 < t) (hε : dualTail Γ t ≤ ε) (a : E n) :
    (1 - ε) * volumeFactor Γ t ≤ theta Γ t a ∧
      theta Γ t a ≤ (1 + ε) * volumeFactor Γ t := by
  refine ⟨le_trans ?_ (theta_lower Γ ht a), (theta_upper Γ ht a).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (sub_le_sub_left hε 1) (volumeFactor_pos Γ ht).le
  · exact mul_le_mul_of_nonneg_right (by linarith) (volumeFactor_pos Γ ht).le

/-- Among all translates, zero attains the largest Gaussian mass. -/
theorem theta_le_origin {t : ℝ} (ht : 0 < t) (a : E n) : theta Γ t a ≤ theta Γ t 0 := by
  rw [poisson_shifted_cos Γ ht a, poisson_shifted_cos Γ ht 0]
  simp only [inner_zero_right, mul_zero, Real.cos_zero, mul_one]
  apply mul_le_mul_of_nonneg_left _ (volumeFactor_pos Γ ht).le
  refine (summable_dualCos Γ ht a).tsum_le_tsum (fun y ↦ ?_) (summable_dualWeight Γ ht)
  exact mul_le_of_le_one_right (dualWeight_nonneg _) (Real.cos_le_one _)

/-- The centered Poisson formula in terms of positive Gaussian masses. -/
theorem poisson_centered {t : ℝ} (ht : 0 < t) :
    theta Γ t 0 = volumeFactor Γ t * theta (dual Γ) t⁻¹ 0 := by
  rw [poisson_shifted_cos Γ ht 0, theta_eq_tsum]
  simp only [inner_zero_right, mul_zero, Real.cos_zero, mul_one, zero_add, dualWeight_eq_rho_inv]

end GDD.Gaussian
