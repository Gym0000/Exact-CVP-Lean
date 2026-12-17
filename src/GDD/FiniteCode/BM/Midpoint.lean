module

public import GDD.FiniteCode.BM.Prefix
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Analytic error budget for guarded Box–Muller cells -/

public section

namespace GDD.FiniteCode.BM

open Set Real
open scoped Real

theorem radius_sq {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : radius u ^ 2 = -2 * log u :=
  sq_sqrt (by linarith [log_neg hu.1 hu.2])

theorem radius_pos {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : 0 < radius u :=
  sqrt_pos.mpr (by linarith [log_neg hu.1 hu.2])

/-- A guarded cell stays on the positive branch of the radial square root. -/
theorem guarded_radial_sq_lower {ρ u : ℝ} (hρ : 0 < ρ) (hu : u ∈ Icc ρ (1 - ρ)) :
    2 * ρ ≤ -2 * log u := by
  linarith [log_le_sub_one_of_pos (hρ.trans_le hu.1), hu.2]

private theorem guarded_mem {ρ u : ℝ} (hρ : 0 < ρ) (hu : u ∈ Icc ρ (1 - ρ)) :
    u ∈ Ioo (0 : ℝ) 1 := ⟨hρ.trans_le hu.1, hu.2.trans_lt (by linarith)⟩

theorem hasDerivAt_radius {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt radius (-(u * radius u)⁻¹) u := by
  have h := (hasDerivAt_sqrt (x := -2 * log u) (by linarith [log_neg hu.1 hu.2])).comp u
    ((hasDerivAt_log hu.1.ne').const_mul (-2))
  change HasDerivAt radius ((1 / (2 * radius u)) * (-2 * u⁻¹)) u at h
  convert h using 1
  field_simp [hu.1.ne', (radius_pos hu).ne']

/-- The derivative of the radius has magnitude at most `ρ⁻²` on the guarded interval. -/
theorem radius_deriv_bound {ρ u : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hu : u ∈ Icc ρ (1 - ρ)) : |-(u * radius u)⁻¹| ≤ (ρ ^ 2)⁻¹ := by
  have hr := radius_pos (guarded_mem hρ hu)
  have hroot : ρ ≤ radius u := by
    apply (sq_le_sq₀ hρ.le hr.le).mp
    rw [radius_sq (guarded_mem hρ hu)]
    nlinarith [mul_le_mul_of_nonneg_left hρ₁ hρ.le, guarded_radial_sq_lower hρ hu]
  rw [abs_neg, abs_of_pos (inv_pos.mpr (mul_pos (hρ.trans_le hu.1) hr))]
  have hmul := mul_le_mul hu.1 hroot hρ.le (hρ.trans_le hu.1).le
  exact inv_anti₀ (by positivity) (by simpa only [pow_two] using hmul)

private theorem radius_close {ρ u v : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hu : u ∈ Icc ρ (1 - ρ)) (hv : v ∈ Icc ρ (1 - ρ)) :
    |radius u - radius v| ≤ (ρ ^ 2)⁻¹ * |u - v| := by
  simpa only [Real.norm_eq_abs] using
    (convex_Icc ρ (1 - ρ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx ↦ (hasDerivAt_radius (guarded_mem hρ hx)).hasDerivWithinAt)
      (fun x hx ↦ by simpa only [Real.norm_eq_abs] using radius_deriv_bound hρ hρ₁ hx) hv hu

private theorem angle_speed_le {ρ u : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hu : u ∈ Icc ρ (1 - ρ)) : radius u * (2 * π) ≤ 16 * (ρ ^ 2)⁻¹ := by
  have hi : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ).2 hρ₁
  have hlog : -log u ≤ ρ⁻¹ := by
    rw [← log_inv]
    have h := log_le_sub_one_of_pos (inv_pos.mpr (hρ.trans_le hu.1))
    linarith [inv_anti₀ hρ hu.1]
  have hr : radius u ≤ 2 * ρ⁻¹ := by
    have hn : 0 ≤ radius u := sqrt_nonneg _
    apply (sq_le_sq₀ hn (by positivity)).mp
    rw [radius_sq (guarded_mem hρ hu)]
    nlinarith [mul_le_mul_of_nonneg_right hi (inv_nonneg.mpr hρ.le)]
  have hInv : ρ⁻¹ ≤ (ρ ^ 2)⁻¹ := inv_anti₀ (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_right hρ₁ hρ.le])
  calc
    _ ≤ (2 * ρ⁻¹) * 8 := mul_le_mul hr (by linarith [pi_le_four]) (by positivity) (by positivity)
    _ ≤ _ := by linarith

/-- At a guarded radius both angular derivatives have magnitude at most `16ρ⁻²`. -/
theorem angular_derivatives_bound {ρ u v : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hu : u ∈ Icc ρ (1 - ρ)) :
    |deriv (fun x ↦ radius u * cos (2 * π * x)) v| ≤ 16 * (ρ ^ 2)⁻¹ ∧
      |deriv (fun x ↦ radius u * sin (2 * π * x)) v| ≤ 16 * (ρ ^ 2)⁻¹ := by
  have ha := (hasDerivAt_id v).const_mul (2 * π)
  have hc := ((hasDerivAt_cos (2 * π * v)).comp v ha).const_mul (radius u)
  have hs := ((hasDerivAt_sin (2 * π * v)).comp v ha).const_mul (radius u)
  have hc' : deriv (fun x ↦ radius u * cos (2 * π * x)) v =
      radius u * (-sin (2 * π * v) * (2 * π)) := by simpa using hc.deriv
  have hs' : deriv (fun x ↦ radius u * sin (2 * π * x)) v =
      radius u * (cos (2 * π * v) * (2 * π)) := by simpa using hs.deriv
  rw [hc', hs']
  have hbound (z : ℝ) (hz : |z| ≤ 1) : |radius u * (z * (2 * π))| ≤ 16 * (ρ ^ 2)⁻¹ := by
    have hn : 0 ≤ radius u := sqrt_nonneg _
    rw [abs_mul, abs_mul, abs_of_nonneg hn, abs_of_pos (by positivity : 0 < 2 * π)]
    refine le_trans (b := radius u * (1 * (2 * π))) ?_ ?_
    · gcongr
    · simpa only [one_mul] using angle_speed_le hρ hρ₁ hu
  exact ⟨hbound _ (by rw [abs_neg]; exact abs_sin_le_one _), hbound _ (abs_cos_le_one _)⟩

private theorem trig_mul_close {ρ u u' v v' : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hu : u ∈ Icc ρ (1 - ρ)) (hu' : u' ∈ Icc ρ (1 - ρ))
    (f : ℝ → ℝ) (habs : ∀ x, |f x| ≤ 1) (hLip : ∀ x y, |f x - f y| ≤ |x - y|) :
    |radius u * f (2 * π * v) - radius u' * f (2 * π * v')| ≤
      (ρ ^ 2)⁻¹ * |u - u'| + 16 * (ρ ^ 2)⁻¹ * |v - v'| := by
  rw [show radius u * f (2 * π * v) - radius u' * f (2 * π * v') =
    (radius u - radius u') * f (2 * π * v) + radius u' * (f (2 * π * v) - f (2 * π * v')) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (habs _)).trans (radius_close hρ hρ₁ hu hu')
  · have hn : 0 ≤ radius u' := sqrt_nonneg _
    rw [abs_mul, abs_of_nonneg hn]
    refine (mul_le_mul_of_nonneg_left (hLip _ _) hn).trans ?_
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * π), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (angle_speed_le hρ hρ₁ hu') (abs_nonneg _)

/-- Evaluate the ideal real expression at the two exact rational midpoints. -/
@[expose] noncomputable def midpointValue {l : ℕ} (q : PrefixPair l) : ℝ × ℝ :=
  boxMuller (cellMidpoint q.1, cellMidpoint q.2)

/-- The value of two grid numerators with `p` fractional bits. -/
@[expose] noncomputable def dyadicPairValue (p : ℕ) (z : ℤ × ℤ) : ℝ × ℝ :=
  (dyadicStep p * z.1, dyadicStep p * z.2)

/-- Contract for a pair evaluator on every guarded prefix. The product norm
is the maximum coordinate error. -/
@[expose] def MidpointAccuracy (p L : ℕ) (eval : PrefixPair (pairPrefixBits p L) → ℤ × ℤ) : Prop :=
  ∀ q, radialCellAccepted L q.1 →
    ‖dyadicPairValue p (eval q) - midpointValue q‖ ≤ 5 * dyadicStep p / 8

/-- The prefix width at Box–Muller precision is at most the radial guard scale. -/
theorem pairPrefix_width_le (p L : ℕ) : dyadicStep (pairPrefixBits p L) ≤ dyadicStep L :=
  dyadicStep_antitone (by unfold pairPrefixBits; omega)

theorem pairPrefix_step (p L : ℕ) :
    dyadicStep (pairPrefixBits p L) = dyadicStep p * dyadicStep L ^ 2 / 1024 := by
  unfold pairPrefixBits
  rw [Nat.mul_comm 2 L]
  simp only [dyadicStep, pow_add, pow_mul, mul_inv, inv_pow]
  norm_num
  ring

/-- Midpoint substitution changes each output by less than `h/16`
for every continuous pair in the two prefix cells. -/
theorem boxMuller_midpoint_close {p L : ℕ} {q : PrefixPair (pairPrefixBits p L)}
    {w : ℝ × ℝ} (hq : radialCellAccepted L q.1)
    (hu : w.1 ∈ prefixCell q.1) (hv : w.2 ∈ prefixCell q.2) :
    ‖boxMuller w - midpointValue q‖ < dyadicStep p / 16 := by
  let ρ := dyadicStep L
  let h := dyadicStep p
  have hρ : 0 < ρ := dyadicStep_pos L
  have hρ₁ : ρ ≤ 1 := (dyadicStep_antitone (Nat.zero_le L)).trans_eq (by simp [dyadicStep])
  have hc := prefixCell_subset_guard ((radialCellAccepted_iff L q.1).mp hq)
  have hw := abs_sub_cellMidpoint_le hu
  have hv' := abs_sub_cellMidpoint_le hv
  have hwidth : dyadicStep (pairPrefixBits p L) = h * ρ ^ 2 / 1024 := pairPrefix_step p L
  have htotal : (ρ ^ 2)⁻¹ * |w.1 - (cellMidpoint q.1 : ℝ)| +
      16 * (ρ ^ 2)⁻¹ * |w.2 - (cellMidpoint q.2 : ℝ)| < h / 16 := by
    have h₀ : 0 < h := dyadicStep_pos p
    calc
      _ ≤ (ρ ^ 2)⁻¹ * (dyadicStep (pairPrefixBits p L) / 2) +
          16 * (ρ ^ 2)⁻¹ * (dyadicStep (pairPrefixBits p L) / 2) := by gcongr
      _ = 17 * h / 2048 := by rw [hwidth]; field_simp; ring
      _ < _ := by linarith
  rw [Prod.norm_def, max_lt_iff]
  constructor
  · exact (trig_mul_close hρ hρ₁ (hc hu) (hc (cellMidpoint_mem _)) cos abs_cos_le_one
      abs_cos_sub_cos_le).trans_lt htotal
  · exact (trig_mul_close hρ hρ₁ (hc hu) (hc (cellMidpoint_mem _)) sin abs_sin_le_one
      abs_sin_sub_sin_le).trans_lt htotal

/-- An interval of width at most `h/4` followed by rounding its midpoint
within `h/2` gives the machine's permitted error of `5h/8`. -/
theorem rounding_bound_of_interval {h lo hi x y : ℝ} (hx : x ∈ Icc lo hi)
    (hw : hi - lo ≤ h / 4) (hy : |y - (lo + hi) / 2| ≤ h / 2) :
    |y - x| ≤ 5 * h / 8 := by
  obtain ⟨ha, hb⟩ := abs_le.mp hy
  exact abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- All points with these prefixes couple within one grid step to any
machine output that meets the midpoint accuracy contract. -/
theorem boxMuller_output_close {p L : ℕ} {q : PrefixPair (pairPrefixBits p L)}
    {w : ℝ × ℝ} {z : ℤ × ℤ} (hq : radialCellAccepted L q.1)
    (hu : w.1 ∈ prefixCell q.1) (hv : w.2 ∈ prefixCell q.2)
    (hz : ‖dyadicPairValue p z - midpointValue q‖ ≤ 5 * dyadicStep p / 8) :
    ‖dyadicPairValue p z - boxMuller w‖ ≤ dyadicStep p := by
  have hm := boxMuller_midpoint_close hq hu hv
  have hs := dyadicStep_pos p
  calc
    _ ≤ ‖dyadicPairValue p z - midpointValue q‖ + ‖midpointValue q - boxMuller w‖ := by
      simpa only [sub_add_sub_cancel] using
        norm_add_le (dyadicPairValue p z - midpointValue q) (midpointValue q - boxMuller w)
    _ ≤ _ := by rw [norm_sub_rev (midpointValue q)]; linarith

end GDD.FiniteCode.BM
