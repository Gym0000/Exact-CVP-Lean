module

public import LinftySVP.Preprocessing.Geometry
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section


/-!
# The fixed width schedule

The depth is the least integer that reaches the width in equation (depth).
All normalized widths are fixed by the dimension before a superlattice is
sampled. These are mathematical definitions; this file does not assert a
machine implementation or a cost bound for computing the schedule.
-/

noncomputable section

namespace LinftySVP.Algorithm

/-- The fixed shortening factor from equation (schedule). -/
def gamma : ℝ := 19 / 20

/-- The dimension-dependent relative error; the zero-dimensional convention is 0. -/
def eta (n : ℕ) : ℝ := 1 / (n : ℝ) ^ 3

/-- `R_j / ell`, defined without any random lattice or scale parameter. -/
def widthRatio (n j : ℕ) : ℝ := (1 + eta n) * gamma⁻¹ ^ j

/-- The normalized target width in equation (depth), using T21's actual factor. -/
def targetRatio (n : ℕ) : ℝ := 8 * (n : ℝ) ^ 5 * Preprocessing.reductionFactor n

theorem gamma_pos : 0 < gamma := by norm_num [gamma]
theorem gamma_inv_pos : 0 < gamma⁻¹ := inv_pos.mpr gamma_pos

theorem eta_nonneg (n : ℕ) : 0 ≤ eta n := by unfold eta; positivity

theorem targetRatio_eq (n : ℕ) :
    targetRatio n = 16 * (n : ℝ) ^ 5 * ((n : ℝ) + 1) := by
  unfold targetRatio Preprocessing.reductionFactor
  ring

theorem targetRatio_le (n : ℕ) : targetRatio n ≤ 16 * ((n : ℝ) + 1) ^ 6 := by
  rw [targetRatio_eq]
  have hpow : (n : ℝ) ^ 5 ≤ ((n : ℝ) + 1) ^ 5 :=
    pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) 5
  nlinarith

end LinftySVP.Algorithm
