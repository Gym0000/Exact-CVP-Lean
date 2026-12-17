module

/-
Copyright (c) 2026 GDD formalization contributors. All rights reserved.
Released under Apache 2.0 license.
-/

public import GDD.Gaussian.Basic
public import GDD.Lattice.Dual
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Euclidean Gaussian Fourier transform

The forward transform uses `exp(-2πi ⟪y,x⟫)`. The function `phase y a`
is the positive phase in the inverse Fourier series for the translate by `a`.
-/

public section

namespace GDD.Gaussian

open GDD.Lattice MeasureTheory
open scoped Real InnerProductSpace FourierTransform

variable {n : ℕ}

/-- The positive Fourier phase at frequency `y` and translation `a`. -/
noncomputable def phase (y a : E n) : ℂ :=
  Complex.exp ((↑(2 * π * ⟪y, a⟫_ℝ) : ℂ) * Complex.I)

lemma phase_eq_exp (y a : E n) :
    phase y a = Complex.exp ((↑(2 * π * ⟪y, a⟫_ℝ) : ℂ) * Complex.I) := by
  unfold phase
  rfl

@[simp] lemma norm_phase (y a : E n) : ‖phase y a‖ = 1 := by
  rw [phase_eq_exp, Complex.norm_exp_ofReal_mul_I]

lemma phase_re (y a : E n) : (phase y a).re = Real.cos (2 * π * ⟪y, a⟫_ℝ) := by
  rw [phase_eq_exp, Complex.exp_ofReal_mul_I_re]

@[simp] lemma phase_zero_left (a : E n) : phase 0 a = 1 := by
  simp [phase]

@[simp] lemma phase_zero_right (y : E n) : phase y 0 = 1 := by
  simp [phase]

lemma phase_neg_add_lattice {L : Submodule ℤ (E n)} {y v : E n} (hy : y ∈ dual L)
    (hv : v ∈ L) (a : E n) : phase (-y) (v + a) = phase (-y) a := by
  obtain ⟨k, hk⟩ := mem_dual_iff.mp hy v hv
  rw [phase_eq_exp, phase_eq_exp, inner_neg_left, inner_neg_left, inner_add_right, hk]
  have h : (↑(2 * π * -((k : ℝ) + ⟪y, a⟫_ℝ)) : ℂ) * Complex.I =
      (↑(2 * π * -⟪y, a⟫_ℝ) : ℂ) * Complex.I + ((-k : ℤ) : ℂ) * (2 * π * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma rho_mul_phase_eq (t : ℝ) (y x : E n) :
    phase (-y) x * (rho t x : ℂ) =
      Complex.exp (-((π / t ^ 2 : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2
        + (-2 * π * Complex.I) * (⟪y, x⟫_ℝ : ℂ)) := by
  rw [phase_eq_exp, inner_neg_left, rho_eq_exp, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma integrable_rho_mul_phase {t : ℝ} (ht : 0 < t) (y : E n) :
    Integrable (fun x : E n ↦ phase (-y) x * (rho t x : ℂ)) := by
  simp_rw [rho_mul_phase_eq]
  exact GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (by simp only [Complex.ofReal_re]; positivity) _ y

/-- Fourier integral of a Gaussian at a positive width. -/
theorem integral_rho_mul_phase {t : ℝ} (ht : 0 < t) (y : E n) :
    (∫ x : E n, phase (-y) x * (rho t x : ℂ)) = ((t ^ n * dualWeight t y : ℝ) : ℂ) := by
  simp_rw [rho_mul_phase_eq]
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add
    (by simp only [Complex.ofReal_re]; positivity) _ y, finrank_euclideanSpace_fin]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpow : (π : ℂ) / ((π / t ^ 2 : ℝ) : ℂ) = ((t ^ 2 : ℝ) : ℂ) := by
    push_cast
    field_simp
  have hcpow : ((t ^ 2 : ℝ) : ℂ) ^ ((n : ℂ) / 2) = ((t ^ n : ℝ) : ℂ) := by
    have hcast : ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, ← Complex.ofReal_cpow (by positivity)]
    congr 1
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le, ← Real.rpow_natCast t n]
    congr 1
    push_cast
    ring
  rw [hpow, hcpow, dualWeight_eq_exp, Complex.ofReal_mul, Complex.ofReal_exp]
  congr 2
  push_cast
  field_simp
  rw [Complex.I_sq]
  ring

/-- The Euclidean Fourier transform of `ρₜ` is `tⁿ exp(-π t² ‖y‖²)`. -/
theorem fourier_rho {t : ℝ} (ht : 0 < t) (y : E n) :
    𝓕 (fun x : E n ↦ (rho t x : ℂ)) y =
      ((t ^ n * Real.exp (-π * t ^ 2 * ‖y‖ ^ 2) : ℝ) : ℂ) := by
  rw [← dualWeight_eq_exp, Real.fourier_eq', ← integral_rho_mul_phase ht y]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul, phase_eq_exp, inner_neg_left, real_inner_comm x y]
  have hsign : -2 * π * ⟪x, y⟫_ℝ = 2 * π * -⟪x, y⟫_ℝ := by ring
  rw [hsign]

end GDD.Gaussian
