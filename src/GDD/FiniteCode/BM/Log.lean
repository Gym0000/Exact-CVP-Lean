module

public import GDD.FiniteCode.BM.Rational
public import GDD.FiniteCode.BM.Midpoint
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Rat.BigOperators

/-! # Rational logarithm bounds for Box–Muller -/

public section

namespace GDD.FiniteCode.BM

open Set Real

@[simp] theorem cast_rationalStep (t : ℕ) : (rationalStep t : ℝ) = dyadicStep t := by
  simp [rationalStep, dyadicStep]

/-- On `[1,2]`, the logarithm lies above the partial sum by at most
`3 * (1/3)^(2t+1)`. -/
theorem logSeries_bounds (t : ℕ) {y : ℚ} (hy : y ∈ Icc 1 2) :
    0 ≤ log (y : ℝ) - (logSeries t y : ℝ) ∧
      log (y : ℝ) - (logSeries t y : ℝ) ≤ (logTail t : ℝ) := by
  let z : ℝ := ((y : ℝ) - 1) / ((y : ℝ) + 1)
  have hy₁ : (1 : ℝ) ≤ y := by exact_mod_cast hy.1
  have hy₂ : (y : ℝ) ≤ 2 := by exact_mod_cast hy.2
  have hp : 0 < (y : ℝ) + 1 := by linarith
  have h₀ : 0 ≤ z := div_nonneg (by linarith) hp.le
  have h₁ : z ≤ 1 / 3 := (div_le_iff₀ hp).mpr (by linarith)
  have hlt : z < 1 := by linarith
  have heq : (1 + z) / (1 - z) = (y : ℝ) := by
    dsimp only [z]
    field_simp [hp.ne']
    ring
  have hlo := sum_range_le_log_div h₀ hlt t
  have hhi := log_div_le_sum_range_add h₀ hlt t
  rw [heq] at hlo hhi
  have hcast : (logSeries t y : ℝ) = 2 * ∑ i ∈ Finset.range t,
      z ^ (2 * i + 1) / (2 * (i : ℝ) + 1) := by simp [logSeries, z]
  have hzsq : z ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := pow_le_pow_left₀ h₀ h₁ _
  have hq : 2 / (1 - z ^ 2) ≤ 3 := (div_le_iff₀ (by linarith : 0 < 1 - z ^ 2)).mpr (by linarith)
  have hrem : 2 * (z ^ (2 * t + 1) / (1 - z ^ 2)) ≤ (logTail t : ℝ) := by
    rw [show 2 * (z ^ (2 * t + 1) / (1 - z ^ 2)) = (2 / (1 - z ^ 2)) * z ^ (2 * t + 1) by ring]
    simp only [logTail, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_pow, Rat.cast_div, Rat.cast_one]
    exact mul_le_mul hq (pow_le_pow_left₀ h₀ h₁ _) (pow_nonneg h₀ _) (by norm_num)
  rw [hcast]
  exact ⟨by linarith, by linarith⟩

theorem logTail_le_step (t : ℕ) : (logTail t : ℝ) ≤ dyadicStep t := by
  calc
    (logTail t : ℝ) = (1 / 9 : ℝ) ^ t := by
      simp only [logTail, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_pow, Rat.cast_div, Rat.cast_one,
        pow_succ, pow_mul]
      norm_num
      ring
    _ ≤ _ := by
      rw [dyadicStep, ← inv_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

/-- Find the binary scaling exponent in at most `L` doublings. -/
@[expose] def scaleExponent (u : ℚ) : ℕ → ℕ
  | 0 => 0
  | L + 1 => if 1 ≤ u then 0 else 1 + scaleExponent (2 * u) L

theorem scaleExponent_spec (L : ℕ) {u : ℚ} (hu : 0 ≤ u) (hu₂ : u ≤ 2)
    (hL : 1 ≤ u * (2 : ℚ) ^ L) :
    scaleExponent u L ≤ L ∧ u * (2 : ℚ) ^ scaleExponent u L ∈ Icc 1 2 := by
  induction L generalizing u with
  | zero => simpa [scaleExponent, hu₂] using hL
  | succ L ih =>
    rw [scaleExponent]
    split_ifs with h
    · simp [h, hu₂]
    · have h' : 1 ≤ 2 * u * (2 : ℚ) ^ L := by rw [pow_succ] at hL; linarith
      obtain ⟨hk, hI⟩ := ih (u := 2 * u) (by positivity) (by linarith [lt_of_not_ge h]) h'
      refine ⟨by omega, ?_⟩
      convert hI using 1
      rw [pow_add, pow_one]
      ring

/-- Apply the logarithm rule to the scaled argument and to `2`, then form
the radicand `-2 log u`. -/
@[expose] def radicandApprox (t L : ℕ) (u : ℚ) : ℚ :=
  let k := scaleExponent u L
  (-2) * (logSeries t (u * (2 : ℚ) ^ k) - (k : ℚ) * logSeries t 2)

theorem radicandApprox_error (t L : ℕ) {u : ℚ} (hu : (u : ℝ) ∈ Icc (dyadicStep L) (1 - dyadicStep L)) :
    |(radicandApprox t L u : ℝ) - (-2 * log (u : ℝ))| ≤ 2 * ((L : ℝ) + 1) * dyadicStep t := by
  let k := scaleExponent u L
  let y := u * (2 : ℚ) ^ k
  have hu₀ : 0 < (u : ℝ) := (dyadicStep_pos L).trans_le hu.1
  have hs : rationalStep L ≤ u := by
    exact_mod_cast (show (rationalStep L : ℝ) ≤ (u : ℝ) by simpa only [cast_rationalStep] using hu.1)
  have hk' : 1 ≤ u * (2 : ℚ) ^ L := (div_le_iff₀ (by positivity)).mp (by
    simpa only [one_div, rationalStep] using hs)
  have hu₂ : u ≤ 2 := by exact_mod_cast (by linarith [hu.2, dyadicStep_pos L] : (u : ℝ) ≤ 2)
  obtain ⟨hk, hy⟩ := scaleExponent_spec L (by exact_mod_cast hu₀.le) hu₂ hk'
  have hlog : log (y : ℝ) = log (u : ℝ) + (k : ℝ) * log 2 := by
    simp only [y, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat]
    rw [log_mul hu₀.ne' (by positivity), log_pow]
  have hY := logSeries_bounds t hy
  have h₂ := logSeries_bounds t (y := 2) (by norm_num)
  norm_num only [Rat.cast_ofNat] at h₂
  have hK : (k : ℝ) ≤ L := by exact_mod_cast hk
  have hErr := logTail_le_step t
  have h₂pos := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h₂.1
  have h₂le : (k : ℝ) * (log 2 - (logSeries t 2 : ℝ)) ≤ (L : ℝ) * dyadicStep t := by
    exact mul_le_mul hK (h₂.2.trans hErr) h₂.1 (Nat.cast_nonneg _)
  have heq : (radicandApprox t L u : ℝ) - (-2 * log (u : ℝ)) =
      2 * (log (y : ℝ) - (logSeries t y : ℝ) - (k : ℝ) * (log 2 - (logSeries t 2 : ℝ))) := by
    change (((-2 * (logSeries t y - (k : ℚ) * logSeries t 2) : ℚ) : ℝ)) - _ = _
    push_cast
    rw [hlog]
    ring
  rw [heq, abs_le]
  have hΔ := (dyadicStep_pos t).le
  have hYle := hY.2.trans hErr
  constructor <;> linarith [hY.1]

/-- Clip the radicand enclosure to the bounds from the radial guard. -/
@[expose] def radicandInterval (t L : ℕ) (u : ℚ) : ℚ × ℚ :=
  let a := radicandApprox t L u
  let e := 2 * ((L : ℚ) + 1) * rationalStep t
  (max (2 * rationalStep L) (a - e), min (2 * (L : ℚ)) (a + e))

theorem guarded_radicand_bounds {L : ℕ} {u : ℝ} (hu : u ∈ Icc (dyadicStep L) (1 - dyadicStep L)) :
    -2 * log u ∈ Icc (2 * dyadicStep L) (2 * (L : ℝ)) := by
  refine ⟨guarded_radial_sq_lower (dyadicStep_pos L) hu, ?_⟩
  have h := log_le_log (dyadicStep_pos L) hu.1
  rw [dyadicStep, log_inv, log_pow] at h
  have h₂ : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) L)]

/-- A guarded input has a rational radicand enclosure of explicit width. -/
theorem radicandInterval_spec (t L : ℕ) {u : ℚ}
    (hu : (u : ℝ) ∈ Icc (dyadicStep L) (1 - dyadicStep L)) :
    let I := radicandInterval t L u
    2 * dyadicStep L ≤ (I.1 : ℝ) ∧
      -2 * log (u : ℝ) ∈ Icc (I.1 : ℝ) (I.2 : ℝ) ∧ (I.2 : ℝ) ≤ 2 * (L : ℝ) ∧
      (I.2 : ℝ) - (I.1 : ℝ) ≤ 4 * ((L : ℝ) + 1) * dyadicStep t := by
  dsimp only [radicandInterval]
  push_cast
  simp only [cast_rationalStep]
  obtain ⟨hlo, hhi⟩ := abs_le.mp (radicandApprox_error t L hu)
  have hb := guarded_radicand_bounds hu
  refine ⟨le_max_left _ _, ⟨max_le hb.1 (by linarith), le_min hb.2 (by linarith)⟩,
    min_le_left _ _, ?_⟩
  linarith [min_le_right (2 * (L : ℝ))
    ((radicandApprox t L u : ℝ) + 2 * ((L : ℝ) + 1) * dyadicStep t),
    le_max_right (2 * dyadicStep L)
    ((radicandApprox t L u : ℝ) - 2 * ((L : ℝ) + 1) * dyadicStep t)]

end GDD.FiniteCode.BM
