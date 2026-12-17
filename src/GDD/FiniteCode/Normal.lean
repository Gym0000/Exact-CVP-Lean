module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Measure.Real

/-! # Scalar standard Gaussian estimates for the finite code -/

public section

namespace GDD.FiniteCode

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Real

/-- A uniform upper bound on the standard normal density. -/
theorem normal_pdf_le_half (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 / 2 := by
  have hs : (2 : ℝ) ≤ √(2 * Real.pi) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    nlinarith [Real.two_le_pi]
  have he : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg x])
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  calc
    (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) ≤ (√(2 * Real.pi))⁻¹ :=
      mul_le_of_le_one_right (by positivity) he
    _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hs

/-- The normal mass of an interval of radius `a` is at most `a`. -/
theorem normal_smallBall_le {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 1).real {x | |x| < a} ≤ a := by
  have hset : {x : ℝ | |x| < a} = Ioo (-a) a := by
    ext x
    change |x| < a ↔ -a < x ∧ x < a
    exact abs_lt
  rw [hset, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  calc
    _ ≤ ∫ _ in Ioo (-a) a, (1 / 2 : ℝ) := by
      apply integral_mono (integrable_gaussianPDFReal _ _).restrict
        (integrableOn_const (measure_Ioo_lt_top (μ := volume)).ne)
      exact fun x ↦ normal_pdf_le_half x
    _ = a := by
      rw [setIntegral_const, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
      simp only [smul_eq_mul]
      ring

/-- The standard normal two-sided tail, obtained by using the Gaussian moment
generating function at the thresholds `T` and `-T`. -/
theorem normal_tail_le {T : ℝ} (hT : 0 ≤ T) :
    (gaussianReal 0 1).real {x | T < |x|} ≤ 2 * Real.exp (-T ^ 2 / 2) := by
  have hu := measure_ge_le_exp_mul_mgf (X := fun x : ℝ ↦ x) T hT
    (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) T)
  have hl := measure_le_le_exp_mul_mgf (X := fun x : ℝ ↦ x) (-T) (neg_nonpos.mpr hT)
    (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-T))
  rw [mgf_fun_id_gaussianReal, ← Real.exp_add] at hu hl
  norm_num at hu hl
  have hu' : (gaussianReal 0 1).real (Ici T) ≤ Real.exp (-T ^ 2 / 2) := by
    rw [show -T ^ 2 / 2 = -(T * T) + T ^ 2 / 2 by ring]
    exact hu
  have hl' : (gaussianReal 0 1).real (Iic (-T)) ≤ Real.exp (-T ^ 2 / 2) := by
    rw [show -T ^ 2 / 2 = -(T * T) + T ^ 2 / 2 by ring]
    exact hl
  refine (measureReal_mono (s₂ := Iic (-T) ∪ Ici T) ?_).trans
    ((measureReal_union_le _ _).trans ?_)
  · intro x hx
    rcases lt_abs.mp (show T < |x| from hx) with h | h
    · exact Or.inr h.le
    · exact Or.inl (by show x ≤ -T; linarith)
  · linarith

/-- A lower density bound on the truncation interval. -/
@[expose] noncomputable def normalDensityFloor (T : ℝ) : ℝ :=
  Real.exp (-T ^ 2 / 2) / √(2 * Real.pi)

theorem normalDensityFloor_pos (T : ℝ) : 0 < normalDensityFloor T := by
  unfold normalDensityFloor
  positivity

theorem normalDensityFloor_le_pdf {x T : ℝ} (hx : |x| ≤ T) :
    normalDensityFloor T ≤ gaussianPDFReal 0 1 x := by
  have hs : x ^ 2 ≤ T ^ 2 := by
    simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg x) ((abs_nonneg x).trans hx)).2 hx
  simp only [normalDensityFloor, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [div_eq_mul_inv, mul_comm ((√(2 * Real.pi))⁻¹) (Real.exp (-x ^ 2 / 2))]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)

private theorem normal_cdf_sub_eq_integral {x y : ℝ} (hxy : x ≤ y) :
    cdf (gaussianReal 0 1) y - cdf (gaussianReal 0 1) x =
      ∫ z in x..y, gaussianPDFReal 0 1 z := by
  let f := cdf (gaussianReal 0 1)
  have h₁ := (cdf (gaussianReal 0 1)).measure_Ioc x y
  have h₂ := gaussianReal_apply_eq_integral 0 one_ne_zero (Ioc x y)
  change f y - f x = _
  rw [measure_cdf, h₂] at h₁
  have hn : 0 ≤ ∫ z in Ioc x y, gaussianPDFReal 0 1 z :=
    integral_nonneg (gaussianPDFReal_nonneg _ _)
  have hdiff : 0 ≤ f y - f x := sub_nonneg.mpr ((monotone_cdf (μ := gaussianReal 0 1)) hxy)
  rw [ENNReal.ofReal_eq_ofReal_iff hn hdiff, ← intervalIntegral.integral_of_le hxy] at h₁
  exact h₁.symm

/-- On the truncation interval the CDF grows at least linearly with its argument. -/
theorem normal_cdf_sub_lower {T x y : ℝ} (hx : |x| ≤ T) (hy : |y| ≤ T) (hxy : x ≤ y) :
    (y - x) * normalDensityFloor T ≤ cdf (gaussianReal 0 1) y - cdf (gaussianReal 0 1) x := by
  rw [normal_cdf_sub_eq_integral hxy, ← smul_eq_mul, ← intervalIntegral.integral_const]
  refine intervalIntegral.integral_mono_on hxy intervalIntegrable_const
    ((integrable_gaussianPDFReal _ _).intervalIntegrable) ?_
  intro z hz
  exact normalDensityFloor_le_pdf (abs_le.mpr
    ⟨(abs_le.mp hx).1.trans hz.1, hz.2.trans (abs_le.mp hy).2⟩)

theorem normal_cdf_strictMono : StrictMono (cdf (gaussianReal 0 1) : ℝ → ℝ) := by
  intro x y hxy
  have h := normal_cdf_sub_lower (le_max_left |x| |y|) (le_max_right |x| |y|) hxy.le
  have hp := mul_pos (sub_pos.mpr hxy) (normalDensityFloor_pos (max |x| |y|))
  linarith

private theorem normal_cdf_sub_upper {x y : ℝ} (hxy : x ≤ y) :
    cdf (gaussianReal 0 1) y - cdf (gaussianReal 0 1) x ≤ (y - x) / 2 := by
  rw [normal_cdf_sub_eq_integral hxy, div_eq_mul_inv, ← smul_eq_mul, ← intervalIntegral.integral_const]
  exact intervalIntegral.integral_mono_on hxy ((integrable_gaussianPDFReal _ _).intervalIntegrable)
    intervalIntegrable_const (fun x _ ↦ by simpa using normal_pdf_le_half x)

theorem normal_cdf_continuous : Continuous (cdf (gaussianReal 0 1) : ℝ → ℝ) := by
  apply (LipschitzWith.continuous (K := 1))
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr (normal_cdf_strictMono.monotone h))]
    linarith [normal_cdf_sub_upper h]
  · rw [abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (normal_cdf_strictMono.monotone h))]
    linarith [normal_cdf_sub_upper h]

theorem normal_cdf_mem (x : ℝ) : cdf (gaussianReal 0 1) x ∈ Ioo (0 : ℝ) 1 := by
  exact ⟨(cdf_nonneg _ (x - 1)).trans_lt (normal_cdf_strictMono (by linarith)),
    (normal_cdf_strictMono (show x < x + 1 by linarith)).trans_le (cdf_le_one _ _)⟩

/-- Every level strictly between zero and one has a standard normal quantile. -/
theorem exists_normal_quantile {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∃ x, cdf (gaussianReal 0 1) x = u := by
  obtain ⟨a, ha⟩ := (tendsto_cdf_atBot (μ := gaussianReal 0 1)).eventually
    (gt_mem_nhds hu.1) |>.exists
  obtain ⟨b, hb⟩ := (tendsto_cdf_atTop (μ := gaussianReal 0 1)).eventually
    (lt_mem_nhds hu.2) |>.exists
  have hab : a ≤ b := normal_cdf_strictMono.le_iff_le.mp (ha.le.trans hb.le)
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab normal_cdf_continuous.continuousOn
    (show u ∈ Icc _ _ from ⟨ha.le, hb.le⟩)
  exact ⟨x, hx⟩

end GDD.FiniteCode
