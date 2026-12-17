module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # The two-dimensional Box–Muller law -/

public section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal Real

namespace GDD.FiniteCode.BM

/-- Lebesgue probability on the open unit interval, carried on `ℝ`. -/
@[expose] noncomputable def unitUniform : Measure ℝ := volume.restrict (Ioo 0 1)

instance : IsProbabilityMeasure unitUniform := by
  constructor
  simp [unitUniform, Real.volume_Ioo]

/-- The radial factor of the Box–Muller transform. -/
@[expose] noncomputable def radius (u : ℝ) : ℝ := √(-2 * log u)

@[fun_prop] theorem measurable_radius : Measurable radius := by
  unfold radius
  exact Real.continuous_sqrt.measurable.comp (measurable_const.mul Real.measurable_log)

/-- The first uniform coordinate controls the radius, and the second controls the angle. -/
@[expose] noncomputable def boxMuller (w : ℝ × ℝ) : ℝ × ℝ :=
  (radius w.1 * cos (2 * π * w.2), radius w.1 * sin (2 * π * w.2))

@[fun_prop] theorem measurable_boxMuller : Measurable boxMuller := by
  unfold boxMuller
  fun_prop

/-- The inverse of a differentiable change of variables on a restricted real interval. -/
private theorem inverse_withDensity {f g f' : ℝ → ℝ} {s t : Set ℝ}
    (hs : MeasurableSet s) (hg : Measurable g) (hf : InjOn f s)
    (hderiv : ∀ x ∈ s, HasDerivAt f (f' x) x) (himage : f '' s = t)
    (hinv : LeftInvOn g f s) :
    MeasurePreserving g (volume.restrict t)
      ((volume.restrict s).withDensity (fun x ↦ ENNReal.ofReal |f' x|)) := by
  refine ⟨hg, Measure.ext fun a ha ↦ ?_⟩
  rw [Measure.map_apply hg ha, Measure.restrict_apply (hg ha), withDensity_apply _ ha,
    Measure.restrict_restrict ha]
  have heq : (g ⁻¹' a) ∩ t = f '' (a ∩ s) := by
    rw [← himage]
    ext y
    constructor
    · rintro ⟨hy, x, hx, rfl⟩
      exact ⟨x, ⟨hinv hx ▸ hy, hx⟩, rfl⟩
    · rintro ⟨x, ⟨ha', hx⟩, rfl⟩
      exact ⟨show g (f x) ∈ a from (hinv hx).symm ▸ ha', ⟨x, hx, rfl⟩⟩
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (ha.inter hs)
    (fun x hx ↦ (hderiv x hx.2).hasDerivWithinAt) (hf.mono inter_subset_right) (fun _ ↦ 1)
  simpa only [heq, lintegral_const, Measure.restrict_apply_univ, one_mul, mul_one] using h

private theorem radius_law :
    MeasurePreserving radius unitUniform
      ((volume.restrict (Ioi 0)).withDensity (fun r ↦ ENNReal.ofReal |-(r * exp (-r ^ 2 / 2))|)) := by
  let f (r : ℝ) := exp (-r ^ 2 / 2)
  have hinv : LeftInvOn radius f (Ioi 0) := by
    intro r hr
    change 0 < r at hr
    simp only [radius, f, log_exp]
    rw [show -2 * (-r ^ 2 / 2) = r ^ 2 by ring, sqrt_sq hr.le]
  apply inverse_withDensity (f := f) measurableSet_Ioi measurable_radius hinv.injOn
    (hderiv := ?_) (himage := ?_) hinv
  · intro r _
    have h := (((hasDerivAt_id r).pow 2).neg.div_const 2).exp
    change HasDerivAt f (exp (-r ^ 2 / 2) * (-(2 * r ^ 1 * 1) / 2)) r at h
    convert h using 1
    ring
  · ext u
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨exp_pos _, exp_lt_one_iff.mpr (by linarith [sq_pos_of_pos hr])⟩
    · intro hu
      have hlog : log u < 0 := log_neg hu.1 hu.2
      refine ⟨radius u, sqrt_pos.mpr (by linarith), ?_⟩
      dsimp only [f, radius]
      rw [sq_sqrt (by linarith : 0 ≤ -2 * log u), show -(-2 * log u) / 2 = log u by ring,
        exp_log hu.1]

private theorem shiftedAngle_law :
    MeasurePreserving (fun v : ℝ ↦ 2 * π * v - π) unitUniform
      ((volume.restrict (Ioo (-π) π)).withDensity (fun _ ↦ ENNReal.ofReal ((2 * π)⁻¹))) := by
  let f (φ : ℝ) := (φ + π) / (2 * π)
  have hp : 0 < 2 * π := by positivity
  have hinv : LeftInvOn (fun v : ℝ ↦ 2 * π * v - π) f (Ioo (-π) π) := by
    intro φ _
    dsimp [f]
    rw [mul_div_cancel₀ _ hp.ne']
    ring
  have h := inverse_withDensity (f := f) (f' := fun _ ↦ (2 * π)⁻¹) (t := Ioo 0 1)
    measurableSet_Ioo (by fun_prop) hinv.injOn (hderiv := ?_) (himage := ?_) hinv
  · simpa only [unitUniform, abs_of_pos (inv_pos.mpr hp)] using h
  · intro φ _
    simpa [f, one_div] using ((hasDerivAt_id φ).add_const π).div_const (2 * π)
  · ext v
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      exact ⟨div_pos (by linarith [hφ.1]) hp, (div_lt_one hp).2 (by linarith [hφ.2])⟩
    · intro hv
      have hφ : 2 * π * v - π ∈ Ioo (-π) π := by
        constructor
        · linarith [mul_pos hp hv.1]
        · linarith [mul_lt_mul_of_pos_left hv.2 hp]
      exact ⟨_, hφ, by dsimp [f]; field_simp; ring⟩

private theorem gaussianPDF_prod_polar (p : ℝ × ℝ) :
    gaussianPDF 0 1 (polarCoord.symm p).1 * gaussianPDF 0 1 (polarCoord.symm p).2 =
      ENNReal.ofReal (exp (-p.1 ^ 2 / 2) * (2 * π)⁻¹) := by
  simp only [gaussianPDF_def, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, polarCoord_symm_apply]
  have he : -(p.1 * cos p.2) ^ 2 / 2 + -(p.1 * sin p.2) ^ 2 / 2 = -p.1 ^ 2 / 2 := by
    calc
      _ = -p.1 ^ 2 / 2 * (cos p.2 ^ 2 + sin p.2 ^ 2) := by ring
      _ = _ := by rw [cos_sq_add_sin_sq, mul_one]
  calc
    _ = (√(2 * π) * √(2 * π))⁻¹ * exp (-(p.1 * cos p.2) ^ 2 / 2 +
        -(p.1 * sin p.2) ^ 2 / 2) := by rw [exp_add, mul_inv]; ring
    _ = _ := by rw [mul_self_sqrt (by positivity), he, mul_comm]

private theorem polar_law : MeasurePreserving polarCoord.symm
    (((volume.restrict (Ioi 0)).withDensity (fun r ↦ ENNReal.ofReal |-(r * exp (-r ^ 2 / 2))|)).prod
      ((volume.restrict (Ioo (-π) π)).withDensity (fun _ ↦ ENNReal.ofReal ((2 * π)⁻¹))))
    ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hm := continuous_polarCoord_symm.measurable
  refine ⟨hm, Measure.ext fun a ha ↦ ?_⟩
  rw [Measure.map_apply hm ha, prod_withDensity (by fun_prop) measurable_const,
    Measure.prod_restrict, withDensity_apply _ (hm ha), ← lintegral_indicator (hm ha),
    gaussianReal_of_var_ne_zero 0 (by norm_num),
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
    withDensity_apply _ ha, ← lintegral_indicator ha]
  let density (p : ℝ × ℝ) := gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2
  change (∫⁻ p in polarCoord.target, _) = ∫⁻ p, a.indicator density p
  rw [← lintegral_comp_polarCoord_symm (a.indicator density)]
  apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
  intro p hp
  have hr : 0 ≤ p.1 := le_of_lt hp.1
  dsimp only
  by_cases h : polarCoord.symm p ∈ a
  · rw [indicator_of_mem (show p ∈ polarCoord.symm ⁻¹' a from h), indicator_of_mem h]
    dsimp only [density]
    rw [gaussianPDF_prod_polar, smul_eq_mul, abs_neg, abs_of_nonneg (mul_nonneg hr (exp_pos _).le),
      ENNReal.ofReal_mul hr, ENNReal.ofReal_mul (exp_pos _).le, mul_assoc]
  · rw [indicator_of_notMem (show p ∉ polarCoord.symm ⁻¹' a from h), indicator_of_notMem h,
      smul_zero]

/-- Independent uniforms on `(0, 1)` give two independent standard normals by Box–Muller. -/
theorem boxMuller_measurePreserving :
    MeasurePreserving boxMuller (unitUniform.prod unitUniform)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hneg : MeasurePreserving (fun x : ℝ ↦ -x) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩
  convert (hneg.prod hneg).comp (polar_law.comp (radius_law.prod shiftedAngle_law)) using 1
  ext w <;> simp [boxMuller, Function.comp_apply, polarCoord_symm_apply, cos_sub_pi, sin_sub_pi]

end GDD.FiniteCode.BM
