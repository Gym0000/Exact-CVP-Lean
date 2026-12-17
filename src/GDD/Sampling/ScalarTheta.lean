module

public import GDD.Sampling.Scalar
import GDD.Gaussian.Theta
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # Uniform scalar theta bounds from one-dimensional Poisson summation -/

public section

noncomputable section

open GDD.Lattice
open scoped InnerProductSpace Matrix Real

namespace GDD.Sampling

private def integerBasis : Basis 1 := ⟨1, by simp⟩

private def integerCoords : ℤ ≃ integerBasis.points :=
  (show ℤ ≃ (Fin 1 → ℤ) from
    { toFun := fun k _ ↦ k
      invFun := fun z ↦ z 0
      left_inv := fun _ ↦ rfl
      right_inv := fun z ↦ funext fun i ↦ congrArg z (Subsingleton.elim 0 i) }).trans
    integerBasis.coords

private theorem integerCoords_apply (k : ℤ) (i : Fin 1) :
    (integerCoords k : E 1) i = k := by
  change (integerBasis.coords (fun _ ↦ k) : E 1) i = k
  rw [Basis.coe_coords, Basis.point_apply]
  simp [integerBasis]

private theorem integerBasis_dual : Lattice.dual integerBasis.points = integerBasis.points := by
  have h : integerBasis.dual = integerBasis := by
    apply Basis.ext
    rw [Basis.dual_mat]
    simp [integerBasis]
  rw [← integerBasis.dual_points, h]

/-- The centered Poisson identity, using the library's one-dimensional Gaussian transformation. -/
theorem scalarTheta_centered_poisson {s : ℝ} (hs : 0 < s) :
    scalarTheta s 0 = s * ∑' k : ℤ, Real.exp (-π * s ^ 2 * (k : ℝ) ^ 2) := by
  rw [scalarTheta_eq]
  have h := Gaussian.scalar_poisson (inv_pos.mpr hs)
  rw [inv_inv] at h
  simp only [inv_pow, div_inv_eq_mul] at h
  simp_rw [scalarWeight_eq, sub_zero]
  convert h using 1
  apply tsum_congr
  intro k
  congr 1
  ring

theorem le_scalarTheta_zero {s : ℝ} (hs : 0 < s) : s ≤ scalarTheta s 0 := by
  have h := Gaussian.inv_le_scalar_gaussian_sum (inv_pos.mpr hs)
  rw [inv_inv] at h
  rw [scalarTheta_eq]
  convert h using 1
  apply tsum_congr
  intro k
  rw [scalarWeight_eq, sub_zero, inv_pow]
  congr 1
  ring

/-- Shifted scalar Poisson summation, in real cosine form. -/
theorem scalarTheta_poisson {s : ℝ} (hs : 0 < s) (c : ℝ) :
    scalarTheta s c / s =
      ∑' k : ℤ, Real.exp (-π * s ^ 2 * (k : ℝ) ^ 2) * Real.cos (2 * π * (k : ℝ) * c) := by
  let a : E 1 := EuclideanSpace.single 0 (-c)
  have ha : a 0 = -c := by simp [a]
  have ht : scalarTheta s c = Gaussian.theta integerBasis.points s a := by
    rw [scalarTheta_eq, Gaussian.theta_eq_tsum, ← integerCoords.tsum_eq]
    apply tsum_congr
    intro k
    rw [scalarWeight_eq, Gaussian.rho_eq_exp, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_one, PiLp.add_apply, ha, integerCoords_apply, neg_add_eq_sub]
  have hv : Gaussian.volumeFactor integerBasis.points s = s := by
    rw [Gaussian.volumeFactor_eq, integerBasis.covolume_points, integerBasis.covolume_eq_abs_det]
    simp [integerBasis]
  rw [ht, Gaussian.poisson_shifted_cos integerBasis.points hs a, hv, integerBasis_dual,
    mul_comm s, mul_div_cancel_right₀ _ hs.ne', ← integerCoords.tsum_eq]
  apply tsum_congr
  intro k
  rw [Gaussian.dualWeight_eq_exp, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one,
    integerCoords_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one, ha]
  simp only [star_trivial, integerCoords_apply, neg_mul, mul_neg, Real.cos_neg]
  ring_nf

private theorem summable_reciprocalWeight {s : ℝ} (hs : 0 < s) :
    Summable fun k : ℤ ↦ Real.exp (-π * s ^ 2 * (k : ℝ) ^ 2) :=
  (Gaussian.summable_scalar_gaussian (inv_pos.mpr hs)).congr (fun k ↦ by
    rw [inv_pow, div_inv_eq_mul]
    congr 1
    ring)

/-- The relative deviation at any center is bounded by the nonzero reciprocal mass. -/
theorem abs_scalarTheta_div_sub_one_le {s : ℝ} (hs : 0 < s) (c : ℝ) :
    |scalarTheta s c / s - 1| ≤ (∑' k : ℤ, Real.exp (-π * s ^ 2 * (k : ℝ) ^ 2)) - 1 := by
  classical
  let w (k : ℤ) := Real.exp (-π * s ^ 2 * (k : ℝ) ^ 2)
  let f (k : ℤ) := w k * Real.cos (2 * π * (k : ℝ) * c)
  have hw : Summable w := summable_reciprocalWeight hs
  have habs (k : ℤ) : ‖f k‖ ≤ w k := by
    dsimp [f, w]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hf := hw.of_norm_bounded habs
  rw [scalarTheta_poisson hs c]
  change |(∑' k, f k) - 1| ≤ (∑' k, w k) - 1
  rw [hf.tsum_eq_add_tsum_ite 0, hw.tsum_eq_add_tsum_ite 0]
  have hw0 : w 0 = 1 := by simp [w]
  have hf0 : f 0 = 1 := by simp [f, hw0]
  rw [hw0, hf0, add_sub_cancel_left, add_sub_cancel_left, ← Real.norm_eq_abs]
  have hcut (g : ℤ → ℝ) (hg : Summable g) : Summable fun k : ℤ ↦ if k = 0 then 0 else g k :=
    (hg.indicator {k | k ≠ 0}).congr (fun k ↦ by by_cases hk : k = 0 <;> simp [hk])
  have htail := hcut f hf
  refine (norm_tsum_le_tsum_norm htail.norm).trans ?_
  apply htail.norm.tsum_le_tsum _ (hcut w hw)
  intro k
  by_cases hk : k = 0
  · simp [hk]
  · simpa only [ite_eq_right (fun h ↦ (hk h).elim)] using habs k

/-- The width threshold for the per-coordinate flatness estimate in a rank-`n` proposal. -/
def scalarWidthThreshold (n : ℕ) : ℝ := √(Real.log (8 * (n : ℝ)) / π)

theorem scalarWidthThreshold_eq (n : ℕ) :
    scalarWidthThreshold n = √(Real.log (8 * (n : ℝ)) / π) := by
  unfold scalarWidthThreshold
  rfl

theorem scalarWidthThreshold_nonneg (n : ℕ) : 0 ≤ scalarWidthThreshold n := by
  rw [scalarWidthThreshold_eq]
  exact Real.sqrt_nonneg _

private theorem reciprocalTail_le {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s)
    (hwide : scalarWidthThreshold n ≤ s) :
    (∑' k : ℤ, Real.exp (-π * s ^ 2 * (k : ℝ) ^ 2)) - 1 ≤ 2 / (8 * (n : ℝ) - 1) := by
  let q : ℝ := (8 * (n : ℝ))⁻¹
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h8 : 1 < 8 * (n : ℝ) := by linarith
  have hq₀ : 0 ≤ q := by unfold q; positivity
  have hq₁ : q < 1 := by simpa [q] using inv_lt_one_of_one_lt₀ h8
  have hsq := pow_le_pow_left₀ (scalarWidthThreshold_nonneg n) hwide 2
  rw [scalarWidthThreshold_eq, Real.sq_sqrt (div_nonneg (Real.log_nonneg h8.le) Real.pi_pos.le)] at hsq
  have hlog : Real.log (8 * (n : ℝ)) ≤ π * s ^ 2 := by
    simpa [mul_comm π] using (div_le_iff₀ Real.pi_pos).mp hsq
  have hbase : Real.exp (-π * s ^ 2) ≤ q := calc
    _ ≤ Real.exp (-Real.log (8 * (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
    _ = q := by rw [Real.exp_neg, Real.exp_log (zero_lt_one.trans h8)]
  let f (k : ℤ) := Real.exp (-π * s ^ 2 * (k : ℝ) ^ 2)
  have heven : f.Even := fun k ↦ by simp [f]
  have hf₀ : f 0 = 1 := by simp [f]
  change (∑' k, f k) - 1 ≤ _
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat heven (summable_reciprocalWeight hs), hf₀,
    add_sub_cancel_left, nsmul_eq_mul]
  have hNat : (∑' k : ℕ+, f k) = ∑' k : ℕ, f ((k + 1 : ℕ) : ℤ) :=
    tsum_pnat_eq_tsum_succ (f := fun j : ℕ ↦ f j)
  rw [hNat]
  have hgeom := (summable_geometric_of_lt_one hq₀ hq₁).mul_left q
  have hmajor (k : ℕ) : f ((k + 1 : ℕ) : ℤ) ≤ q * q ^ k := by
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    calc
      _ ≤ Real.exp (-π * s ^ 2 * ((k : ℝ) + 1)) := by
        change Real.exp (-π * s ^ 2 * (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2) ≤ _
        apply Real.exp_le_exp.mpr
        push_cast
        exact mul_le_mul_of_nonpos_left (le_self_pow₀ hk (by decide : 2 ≠ 0))
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg s))
      _ = Real.exp (-π * s ^ 2) ^ (k + 1) := by
        rw [← Real.exp_nat_mul]
        push_cast
        congr 1
        ring
      _ ≤ q * q ^ k := by
        rw [pow_succ']
        exact mul_le_mul hbase (pow_le_pow_left₀ (Real.exp_pos _).le hbase k) (by positivity) hq₀
  have hsumm := Summable.of_nonneg_of_le (fun k ↦ (Real.exp_pos _).le) hmajor hgeom
  calc
    _ ≤ 2 * ∑' k : ℕ, q * q ^ k :=
      mul_le_mul_of_nonneg_left (hsumm.tsum_le_tsum hmajor hgeom) (by norm_num)
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq₀ hq₁]
      dsimp [q]
      have hd : (0 : ℝ) < 8 * n - 1 := sub_pos.mpr h8
      field_simp

/-- The paper's uniform flatness bound at (s ≥ sqrt{log(8n)/π}). -/
theorem scalarTheta_relative_error {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s)
    (hwide : scalarWidthThreshold n ≤ s) (c : ℝ) :
    |scalarTheta s c / s - 1| ≤ 1 / (3 * (n : ℝ)) := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine (abs_scalarTheta_div_sub_one_le hs c).trans ((reciprocalTail_le hn hs hwide).trans ?_)
  apply (div_le_div_iff₀ (by linarith : 0 < 8 * (n : ℝ) - 1) (by positivity)).mpr
  linarith

/-- Lower and upper bounds on the normalizing mass, uniform over the real center. -/
theorem scalarTheta_bounds {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s)
    (hwide : scalarWidthThreshold n ≤ s) (c : ℝ) :
    (1 - 1 / (3 * (n : ℝ))) * s ≤ scalarTheta s c ∧
      scalarTheta s c ≤ (1 + 1 / (3 * (n : ℝ))) * s := by
  obtain ⟨hl, hu⟩ := abs_le.mp (scalarTheta_relative_error hn hs hwide c)
  exact ⟨(le_div_iff₀ hs).mp (by linarith), (div_le_iff₀ hs).mp (by linarith)⟩

end GDD.Sampling
