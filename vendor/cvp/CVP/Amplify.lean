module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
namespace CVP.Amplify

/-- In one trial the chain of lower bounds gives the contraction step.
Nothing is divided by `p0`, so the case `p0 = 0` is covered. -/
theorem one_trial_step (b : ℕ) (p0 p1 selected ready solved : ℝ)
    (hsel : p0 / (4 * 2 ^ b) ≤ selected)
    (hready : selected / 2 ≤ ready)
    (hsolved : ready / 4 ≤ solved)
    (hp1 : p1 ≤ p0 - solved) :
    p1 ≤ (1 - 1 / (32 * 2 ^ b : ℝ)) * p0 := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 ^ b := ⟨_, rfl⟩
  rw [← hc] at hsel ⊢
  have e : p0 / (32 * c) = p0 / (4 * c) / 2 / 4 := by
    rw [div_div, div_div]
    congr 1
    ring
  have key : p0 / (32 * c) ≤ solved := by
    rw [e]
    linarith
  calc p1 ≤ p0 - p0 / (32 * c) := by linarith
    _ = (1 - 1 / (32 * c)) * p0 := by ring

/-- After `n ≥ 32·2^b·t` trials the failure probability is at most `e^{-t}`. -/
theorem repeated_trials (b t n : ℕ) (p : ℕ → ℝ) (h0 : p 0 ≤ 1)
    (step : ∀ i < n, p (i + 1) ≤ (1 - 1 / (32 * 2 ^ b : ℝ)) * p i)
    (budget : 32 * 2 ^ b * t ≤ n) :
    p n ≤ Real.exp (-(t : ℝ)) := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 32 * 2 ^ b := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 1 - 1 / M := ⟨_, rfl⟩
  have step' : ∀ i < n, p (i + 1) ≤ q * p i := by
    intro i hi
    rw [hq, hM]
    exact step i hi
  have hMpos : (0 : ℝ) < M := by rw [hM]; positivity
  have hMne : M ≠ 0 := ne_of_gt hMpos
  have hM1 : (1 : ℝ) ≤ M := by
    have : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
    rw [hM]; linarith
  have hq0 : 0 ≤ q := by
    have : 1 / M ≤ 1 := (div_le_one hMpos).mpr hM1
    rw [hq]; linarith
  have hq1 : q ≤ 1 := by
    have : 0 ≤ 1 / M := by positivity
    rw [hq]; linarith
  -- iterate the one-step contraction
  have iter : ∀ k ≤ n, p k ≤ q ^ k * p 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := step' k (by omega)
      have h2 := ih (by omega)
      calc p (k + 1) ≤ q * p k := h1
        _ ≤ q * (q ^ k * p 0) := mul_le_mul_of_nonneg_left h2 hq0
        _ = q ^ (k + 1) * p 0 := by ring
  have hle : p n ≤ q ^ n :=
    calc p n ≤ q ^ n * p 0 := iter n le_rfl
      _ ≤ q ^ n * 1 := mul_le_mul_of_nonneg_left h0 (pow_nonneg hq0 n)
      _ = q ^ n := mul_one _
  -- 1 - 1/M ≤ exp(-1/M)
  have hqexp : q ≤ Real.exp (-(1 / M)) := by
    have := Real.add_one_le_exp (-(1 / M))
    rw [hq]; linarith
  have hN : ((32 * 2 ^ b * t : ℕ) : ℝ) = M * t := by
    rw [hM]; norm_cast
  have hcancel : M * (t : ℝ) * (-(1 / M)) = -(t : ℝ) := by
    rw [show M * (t : ℝ) * (-(1 / M)) = -((t : ℝ) * (M * M⁻¹)) by ring,
      mul_inv_cancel₀ hMne, mul_one]
  calc p n ≤ q ^ n := hle
    _ ≤ q ^ (32 * 2 ^ b * t) := pow_le_pow_of_le_one hq0 hq1 budget
    _ ≤ Real.exp (-(1 / M)) ^ (32 * 2 ^ b * t) := pow_le_pow_left₀ hq0 hqexp _
    _ = Real.exp (((32 * 2 ^ b * t : ℕ) : ℝ) * (-(1 / M))) :=
        (Real.exp_nat_mul _ _).symm
    _ = Real.exp (-(t : ℝ)) := by rw [hN, hcancel]

end CVP.Amplify
