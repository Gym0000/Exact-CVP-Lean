module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A finite upper-tail estimate for relative excess above a baseline -/

public section
namespace CVP.FiniteMass

open Finset

-- Sum the nonnegative excesses I * w i - W.
-- On B each excess is at least δ * W, while their total is at most
-- Fintype.card ι * (I * U). Dividing by W > 0 gives the claim.
theorem defect_markov_le {ι : Type*} [Fintype ι] (B : Finset ι) (w : ι → ℝ)
    (I W U δ : ℝ) (hW : 0 < W)
    (base : ∀ i, W ≤ I * w i)
    (avg : I * (∑ i, w i) ≤ (Fintype.card ι : ℝ) * (W + I * U))
    (large : ∀ i ∈ B, δ ≤ I * (w i / W) - 1) :
    δ * (B.card : ℝ) ≤ (Fintype.card ι : ℝ) * (I * U / W) := by
  have hexcess : ∀ i, 0 ≤ I * w i - W := by
    intro i
    exact sub_nonneg.mpr (base i)
  have hlower : ∀ i ∈ B, δ * W ≤ I * w i - W := by
    intro i hi
    have h := large i hi
    rw [← mul_div_assoc] at h
    have h' : δ + 1 ≤ I * w i / W := by
      linarith
    have h'' := (le_div_iff₀ hW).mp h'
    linarith
  rw [← mul_div_assoc, le_div_iff₀ hW]
  calc
    δ * (B.card : ℝ) * W
        = ∑ _i ∈ B, δ * W := by
            rw [sum_const, nsmul_eq_mul]
            ring
    _ ≤ ∑ i ∈ B, (I * w i - W) :=
          sum_le_sum hlower
    _ ≤ ∑ i, (I * w i - W) := by
          apply sum_le_sum_of_subset_of_nonneg (subset_univ B)
          intro i _ _
          exact hexcess i
    _ = I * (∑ i, w i) - (Fintype.card ι : ℝ) * W := by
          rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ]
    _ ≤ (Fintype.card ι : ℝ) * (I * U) := by
          linarith

end CVP.FiniteMass
