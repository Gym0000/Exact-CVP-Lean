module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Stability of normalized masses on a finite partition

Two families each sum to one. The pointwise product bound converts an
upper bound into a two-sided bound for a specified part. Nonnegativity
of the individual entries is not needed for this implication.
-/

public section
namespace CVP.FiniteMass
open Finset

theorem spread {ι : Type*} [Fintype ι] (p q : ι → ℝ) (s t : ℝ)
    (ht : 0 < t)
    (ps : ∑ i, p i = 1) (qs : ∑ i, q i = 1)
    (cap : ∀ i, p i ≤ t) (capQ : ∀ i, q i ≤ t)
    (same : ∀ i, p i * q i ≤ s * t) (hs : s ≤ t) :
    |(Fintype.card ι : ℝ) * s - 1| ≤ (Fintype.card ι : ℝ) * t - 1 := by
  -- Expanding (t - p i)(t - q i) ≥ 0 gives the pointwise bound.
  have point : ∀ i, p i + q i ≤ t + s := by
    intro i
    apply (mul_le_mul_iff_right₀ ht).mp
    nlinarith [mul_nonneg (sub_nonneg.mpr (cap i))
      (sub_nonneg.mpr (capQ i)), same i]
  -- Summing yields 2 ≤ card ι * (t + s).
  have total : (2 : ℝ) ≤ (Fintype.card ι : ℝ) * (t + s) := by
    calc
      (2 : ℝ) = ∑ i, (p i + q i) := by
        rw [sum_add_distrib, ps, qs]
        norm_num
      _ ≤ ∑ _i : ι, (t + s) := sum_le_sum fun i _ => point i
      _ = (Fintype.card ι : ℝ) * (t + s) := by
        simp [nsmul_eq_mul]
  have upper := mul_le_mul_of_nonneg_left hs
    (show (0 : ℝ) ≤ (Fintype.card ι : ℝ) by positivity)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end CVP.FiniteMass
