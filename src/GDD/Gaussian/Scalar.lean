module

public import GDD.Gaussian.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-! # The one-dimensional Gaussian transformation and lower bound -/

public section

namespace GDD.Gaussian

open GDD.Lattice
open scoped Matrix Real

/-- The Gaussian sequence indexed by the integers is summable. -/
theorem summable_scalar_gaussian {t : ℝ} (ht : 0 < t) :
    Summable fun k : ℤ ↦ Real.exp (-π * (k : ℝ) ^ 2 / t ^ 2) := by
  let B : Lattice.Basis 1 := ⟨1, by simp⟩
  let z (k : ℤ) : Fin 1 → ℤ := fun _ ↦ k
  have hzinj : Function.Injective z := fun _ _ h ↦ congrFun h 0
  have h := ((summable_rho B.points ht).comp_injective B.coords.injective).comp_injective hzinj
  refine h.congr fun k ↦ ?_
  change rho t (B.coords (z k) : E 1) = _
  rw [Basis.coe_coords, rho_eq_exp, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one,
    Basis.point_apply, show B.mat = 1 from rfl, Matrix.one_mulVec]

/-- Jacobi's Gaussian identity with reciprocal scale `a⁻¹`. -/
theorem scalar_poisson {a : ℝ} (ha : 0 < a) :
    (∑' k : ℤ, Real.exp (-π * a ^ 2 * (k : ℝ) ^ 2)) =
      a⁻¹ * ∑' k : ℤ, Real.exp (-π / a ^ 2 * (k : ℝ) ^ 2) := by
  have h := Real.tsum_exp_neg_mul_int_sq (sq_pos_of_pos ha)
  rw [← Real.sqrt_eq_rpow, Real.sqrt_sq ha.le, one_div] at h
  exact h

/-- The zero term on the reciprocal side gives the lower bound `a⁻¹`. -/
theorem inv_le_scalar_gaussian_sum {a : ℝ} (ha : 0 < a) :
    a⁻¹ ≤ ∑' k : ℤ, Real.exp (-π * a ^ 2 * (k : ℝ) ^ 2) := by
  rw [scalar_poisson ha]
  have h := (summable_scalar_gaussian ha).le_tsum (0 : ℤ) (fun k _ ↦ (Real.exp_pos _).le)
  have harg (k : ℤ) : -π * (k : ℝ) ^ 2 / a ^ 2 = -π / a ^ 2 * (k : ℝ) ^ 2 := by ring
  simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_div, Real.exp_zero] at h
  simp_rw [harg] at h
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ha.le)

end GDD.Gaussian
