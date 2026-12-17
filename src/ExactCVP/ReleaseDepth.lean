import CVP.TreeInventory
import CVP.UniformRate
import Mathlib
import ExactCVP.ReleaseDepthWeight
import ExactCVP.ReleaseDepthTV

/-!
# A dimension-only budget for the finite randomized tree

* `eventually_scheduled_bounds` supplies the integer inequalities for all
  three reductions with the original dimension's padding.
* `exists_dimension_cutoff` also pays for an arbitrary fixed logarithmic
  weight bound and a polynomial factor in the final total variation error.
* `eventually_dimension_budget_of_isBigO` accepts a general majorant for the
  logarithms of all weights at a rank, including the log of a single sequence.

The common cutoff precedes every choice made within the projected tree.
-/

namespace CVPRelease.Depth

open CVP.Parameters Filter Asymptotics

variable {c : Schedule} {ρ δ : ℝ} {n J m d M k : ℕ} {B C r W : ℝ}

/-- A single rank suffices for all three reductions and the entire depth range. -/
theorem eventually_scheduled_bounds (hc : Fits c ρ δ) :
    ∀ᶠ n in atTop, ∀ J : ℕ, 4 ≤ J → J ≤ maxDepth n →
      ∀ d : ℕ, d = hot c n ∨ d = labels c n ∨ d = cold c n →
        8 * (J + 1) ≤ d ∧ (2 * J + 1) * J + 4 ≤ padding n ∧ 4 * 4 ^ J ≤ (2 : ℕ) ^ d := by
  filter_upwards [eventually_depth_le_reduction hc, eventually_depth_bits]
    with n hred hbits J _ hJ d hd
  have h := hred J hJ d (cold_le_scheduled hd)
  exact ⟨h, hbits J hJ, four_mul_pow_le h⟩

/-- A certificate at one original rank. `B` bounds the logarithm of a
weight. The cost multiplier is `C * (n + 1)^k`. All trial counts use
natural subtraction even for projections with rank smaller than `d`. -/
structure DimensionBudget (c : Schedule) (n : ℕ) (B C : ℝ) (k : ℕ) : Prop where
  reduction : 8 * (maxDepth n + 1) ≤ cold c n
  bits : (2 * maxDepth n + 1) * maxDepth n + 4 ≤ padding n
  log_bound : B ≤ (padding n : ℝ) / 2
  tv : ∀ m ≤ n, ∀ d : ℕ,
    (2 : ℝ) ^ (m - d + 4 * padding n) * (C * ((n : ℝ) + 1) ^ k) *
      (2 : ℝ) ^ (-((n : ℝ) ^ 3)) ≤ (2 : ℝ) ^ (-(padding n : ℝ)) / 16

namespace DimensionBudget

/-- Specialize the two extremal comparisons to a scheduled call. -/
theorem scheduled (h : DimensionBudget c n B C k) (hJ : J ≤ maxDepth n)
    (hd : d = hot c n ∨ d = labels c n ∨ d = cold c n) :
    8 * (J + 1) ≤ d ∧ (2 * J + 1) * J + 4 ≤ padding n ∧ 4 * 4 ^ J ≤ (2 : ℕ) ^ d := by
  have hred := (Nat.mul_le_mul_left 8 (Nat.add_le_add_right hJ 1)).trans
    (h.reduction.trans (cold_le_scheduled hd))
  exact ⟨hred, (depth_bits_mono hJ).trans h.bits, four_mul_pow_le hred⟩

/-- The rate comparison holds even without a restriction on the projected rank. -/
theorem rate (h : DimensionBudget c n B C k) (hJ : J ≤ maxDepth n) (hM : M = 4 ^ J)
    (hr : r ≤ (2 : ℝ) ^ (m - d + 1) / M) :
    (2 * (M : ℝ)) ^ J * r ≤ (2 : ℝ) ^ (m - d + padding n) :=
  rate_le hM ((depth_bits_mono hJ).trans h.bits) hr

theorem weight (h : DimensionBudget c n B C k) (hJ : J ≤ maxDepth n) (hM : M = 4 ^ J)
    (hW : W ≤ (2 : ℝ) ^ ((padding n : ℝ) / 2)) :
    2 * (M : ℝ) * W ≤ (2 : ℝ) ^ padding n :=
  weight_le hM ((depth_bits_mono hJ).trans h.bits) hW

theorem weight_of_log (h : DimensionBudget c n B C k) (hJ : J ≤ maxDepth n) (hM : M = 4 ^ J)
    (hW : Real.logb 2 W ≤ B) :
    2 * (M : ℝ) * W ≤ (2 : ℝ) ^ padding n :=
  weight_le_of_log_le hM ((depth_bits_mono hJ).trans h.bits) (hW.trans h.log_bound)

end DimensionBudget

/-- A single eventual certificate for a fixed schedule and any logarithmic
majorant with the indicated growth. The logarithm of a weight sequence
can itself be used as `g`. -/
theorem eventually_dimension_budget_of_isBigO (hc : Fits c ρ δ) {g : ℕ → ℝ}
    (hg : g =O[atTop] (fun n => (n : ℝ) / (ell n : ℝ) ^ 2)) (C : ℝ) (k : ℕ) :
    ∀ᶠ n in atTop, DimensionBudget c n (g n) C k := by
  filter_upwards [eventually_maxDepth_le_cold hc, eventually_maxDepth_bits,
    eventually_log_le_half hg, eventually_tv_le C k] with n hred hbits hlog htv
  exact ⟨hred, hbits, hlog, htv⟩

/-- No asymptotic hypotheses are needed for fixed constants `A`, `C` and `k`. -/
theorem eventually_dimension_budget (hc : Fits c ρ δ) (A C : ℝ) (k : ℕ) :
    ∀ᶠ n in atTop, DimensionBudget c n (A * ((n : ℝ) / (ell n : ℝ) ^ 2)) C k :=
  eventually_dimension_budget_of_isBigO hc
    ((isBigO_refl (fun n : ℕ => (n : ℝ) / (ell n : ℝ) ^ 2) atTop).const_mul_left A) C k

/-- Explicit quantifier order for a consumer. The requested minimum padding
and the fixed constants are chosen before the common dimension threshold. -/
theorem exists_dimension_cutoff (hc : Fits c ρ δ) (L : ℕ) (A C : ℝ) (k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, L ≤ padding n ∧
      DimensionBudget c n (A * ((n : ℝ) / (ell n : ℝ) ^ 2)) C k :=
  eventually_atTop.mp ((tendsto_padding.eventually (eventually_ge_atTop L)).and
    (eventually_dimension_budget hc A C k))

end CVPRelease.Depth
