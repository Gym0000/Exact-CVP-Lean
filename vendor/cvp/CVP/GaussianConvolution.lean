module

public import CVP.GaussianProduct
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Widening a Gaussian by convolution

The shift is integrated over the ambient space, not over a list of
representatives. Absolute integrability is obtained from the exact
positive integral of each summand. The same positive normalization
then cancels on the two sides of any uniform comparison.
-/

@[expose] public section
noncomputable section
namespace CVP.GaussianMass

open RankGap MeasureTheory Module
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s t v : ℝ}

/-- Complete the square before integrating. -/
theorem complete_square (hs : 0 < s) (ht : 0 < t) (hv : 0 < v)
    (h : v^2 = s^2 + t^2) (x y : E) :
    weight s (x+y) * weight t y =
      weight v x * weight (s*t/v) ((t^2/v^2) • x + y) := by
  simp only [weight, ← Real.exp_add, norm_add_sq_real, real_inner_smul_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos (show 0 < t^2/v^2 by positivity)]
  congr 1
  field_simp
  rw [show v^4 = (s^2+t^2)^2 by rw [← h]; ring, h]
  ring

section Integral
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem weight_integral (hs : 0 < s) :
    (∫ x : E, weight s x) = s ^ finrank ℝ E := by
  have h : 0 < Real.pi / s^2 := by positivity
  have e : (fun x : E => weight s x) =
      (fun x => Real.exp (-(Real.pi / s^2) * ‖x‖^2)) := by
    funext x; unfold weight; congr 1; ring
  rw [e, GaussianFourier.integral_rexp_neg_mul_sq_norm h,
    show Real.pi / (Real.pi / s^2) = s^2 by field_simp]
  rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le,
    show ((2:ℕ):ℝ) * ((finrank ℝ E : ℝ)/2) = finrank ℝ E by push_cast; ring,
    Real.rpow_natCast]

theorem weight_integrable (hs : 0 < s) : Integrable (fun x : E => weight s x) := by
  by_contra h
  exact (pow_pos hs (finrank ℝ E)).ne' ((weight_integral hs).symm.trans (integral_undef h))

theorem weight_convolution (hs : 0 < s) (ht : 0 < t) (hv : 0 < v)
    (h : v^2 = s^2 + t^2) (x : E) :
    (∫ y : E, weight s (x+y) * weight t y) =
      weight v x * (s*t/v)^finrank ℝ E := by
  simp_rw [complete_square hs ht hv h x]
  rw [integral_const_mul, integral_add_left_eq_self, weight_integral (by positivity)]

theorem shifted_convolution (K : AddSubgroup E) [DiscreteTopology K]
    (hs : 0 < s) (ht : 0 < t) (hv : 0 < v) (h : v^2 = s^2 + t^2) (x : E) :
    Integrable (fun y => shifted K s (x+y) * weight t y) ∧
    (∫ y, shifted K s (x+y) * weight t y) =
      shifted K v x * (s*t/v)^finrank ℝ E := by
  let _ : Countable K := countable K
  let F := fun k : K => fun y : E => weight s (x+k+y) * weight t y
  have each (k : K) : ∫ y, F k y = weight v (x+k) * (s*t/v)^finrank ℝ E :=
    weight_convolution hs ht hv h _
  have pos : 0 < (s*t/v)^finrank ℝ E := by positivity
  have integrable (k : K) : Integrable (F k) := by
    by_contra no
    exact (mul_pos (weight_pos ..) pos).ne' ((each k).symm.trans (integral_undef no))
  have sum : Summable (fun k : K => ∫ y, ‖F k y‖) := by
    apply ((summable K hv x).mul_right ((s*t/v)^finrank ℝ E)).congr
    intro k
    rw [← each]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y =>
      (Real.norm_of_nonneg (mul_pos (weight_pos ..) (weight_pos ..)).le).symm)
  have all : (∫ y, shifted K s (x+y) * weight t y) =
      shifted K v x * (s*t/v)^finrank ℝ E := by
    have pointwise (y : E) : shifted K s (x+y) * weight t y = ∑' k : K, F k y := by
      rw [shifted, ← tsum_mul_right]
      exact tsum_congr fun k => by rw [add_right_comm x y]
    simp_rw [pointwise]
    rw [← integral_tsum_of_summable_integral_norm integrable sum]
    simp_rw [each]
    exact tsum_mul_right
  refine ⟨?_, all⟩
  by_contra no
  exact (mul_pos (shift_pos K hv x) pos).ne' (all.symm.trans (integral_undef no))

end Integral

variable [FiniteDimensional ℝ E]

/-- Widen any comparison holding simultaneously for all translations.
The coefficients are constant across translations and may be signed. -/
theorem widen (K L : AddSubgroup E) [DiscreteTopology K] [DiscreteTopology L]
    (hs : 0 < s) (hsv : s ≤ v) {A B : ℝ}
    (bound : ∀ y, A * shifted K s y ≤ B * shifted L s y) (x : E) :
    A * shifted K v x ≤ B * shifted L v x := by
  rcases hsv.eq_or_lt with he | lt
  · exact he ▸ bound x
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let t := Real.sqrt (v^2 - s^2)
  have h : 0 < v^2 - s^2 := by nlinarith
  have ht := Real.sqrt_pos.mpr h
  have hv := hs.trans lt
  have eq : v^2 = s^2 + t^2 := by unfold t; rw [Real.sq_sqrt h.le]; ring
  obtain ⟨iK, k⟩ := shifted_convolution K hs ht hv eq x
  obtain ⟨iL, l⟩ := shifted_convolution L hs ht hv eq x
  have le := integral_mono (iK.const_mul A) (iL.const_mul B) (fun y => by
    change A * (_ * weight _ y) ≤ B * (_ * weight _ y)
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (bound _) (weight_pos ..).le)
  rw [integral_const_mul, integral_const_mul, k, l, ← mul_assoc, ← mul_assoc] at le
  exact (mul_le_mul_iff_left₀ (show 0 < (s*t/v)^finrank ℝ E by positivity)).mp le

/-- The ambient-dimensional normalized centered mass is nonincreasing.
Apply it inside the real span to obtain the intrinsic rank exponent. -/
theorem normalized_mono (K : AddSubgroup E) [DiscreteTopology K] (hs : 0 < s) (hsv : s ≤ v) :
    mass (K:Set E) v / v^finrank ℝ E ≤ mass (K:Set E) s / s^finrank ℝ E := by
  rcases hsv.eq_or_lt with he | lt
  · rw [he]
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let t := Real.sqrt (v^2 - s^2)
  have h : 0 < v^2 - s^2 := by nlinarith
  have ht : 0 < t := Real.sqrt_pos.mpr h
  have hv := hs.trans lt
  have eq : v^2 = s^2 + t^2 := by unfold t; rw [Real.sq_sqrt h.le]; ring
  obtain ⟨iK, k⟩ := shifted_convolution K hs ht hv eq (0:E)
  have le := integral_mono iK ((weight_integrable (E := E) ht).const_mul (mass (K:Set E) s))
    (fun y => mul_le_mul_of_nonneg_right (centered K hs (0+y)) (weight_pos t y).le)
  rw [k, shift_zero, integral_const_mul, weight_integral ht, div_pow, mul_pow] at le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at le
  apply (mul_le_mul_iff_left₀ (pow_pos ht (finrank ℝ E))).mp
  simpa only [mul_assoc, mul_comm, mul_left_comm] using le

end CVP.GaussianMass
