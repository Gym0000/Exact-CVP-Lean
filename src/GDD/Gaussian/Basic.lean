module

/-
Copyright (c) 2026 GDD and FasterSVP formalization contributors. All rights reserved.
Released under Apache 2.0 license.
-/

public import GDD.Lattice.Basic
public import Mathlib.Algebra.Module.ZLattice.Summable
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Gaussian weights and lattice mass

The width convention is `ρₜ(x) = exp(-π‖x‖²/t²)`. The translated lattice mass
`theta Γ t a` uses one summand per point of `Γ + a`.
-/

public section

namespace GDD.Gaussian

open GDD.Lattice
open scoped Real Topology

variable {F : Type*} [NormedAddCommGroup F]

/-- The Gaussian weight at width `t`. Use positive widths in analytical statements. -/
noncomputable def rho (t : ℝ) (x : F) : ℝ :=
  Real.exp (-π * ‖x‖ ^ 2 / t ^ 2)

lemma rho_eq_exp (t : ℝ) (x : F) : rho t x = Real.exp (-π * ‖x‖ ^ 2 / t ^ 2) := by
  unfold rho
  rfl

@[simp] lemma rho_zero (t : ℝ) : rho t (0 : F) = 1 := by
  simp [rho]

lemma rho_pos (t : ℝ) (x : F) : 0 < rho t x := Real.exp_pos _

lemma rho_nonneg {t : ℝ} (x : F) : 0 ≤ rho t x := (rho_pos t x).le

lemma continuous_rho (t : ℝ) : Continuous (rho t : F → ℝ) := by
  unfold rho
  fun_prop

/-- The Gaussian weight at reciprocal width, written with no division in the exponent. -/
noncomputable def dualWeight (s : ℝ) (x : F) : ℝ :=
  Real.exp (-π * s ^ 2 * ‖x‖ ^ 2)

lemma dualWeight_eq_exp (s : ℝ) (x : F) :
    dualWeight s x = Real.exp (-π * s ^ 2 * ‖x‖ ^ 2) := by
  unfold dualWeight
  rfl

lemma dualWeight_eq_rho_inv (s : ℝ) (x : F) : dualWeight s x = rho s⁻¹ x := by
  rw [dualWeight, rho, inv_pow, div_inv_eq_mul]
  congr 1
  ring

@[simp] lemma dualWeight_zero (s : ℝ) : dualWeight s (0 : F) = 1 := by
  rw [dualWeight_eq_rho_inv, rho_zero]

lemma dualWeight_nonneg {s : ℝ} (x : F) : 0 ≤ dualWeight s x := (Real.exp_pos _).le

/-- Gaussian mass indexed by the subtype of points of a set. -/
noncomputable def rhoSet (t : ℝ) (S : Set F) : ℝ := ∑' x : S, rho t (x : F)

lemma rhoSet_eq_tsum (t : ℝ) (S : Set F) : rhoSet t S = ∑' x : S, rho t (x : F) := by
  unfold rhoSet
  rfl

section Discrete

variable [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
private lemma rho_le_norm_inv_pow {a : ℝ} (ha : 0 < a) (m : ℕ) {x : F} (hx : x ≠ 0) :
    Real.exp (-(a * ‖x‖ ^ 2)) ≤ (m.factorial : ℝ) / a ^ m * ‖x‖⁻¹ ^ (2 * m) := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have harg : 0 ≤ a * ‖x‖ ^ 2 := by positivity
  have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have hlow : 0 < (a * ‖x‖ ^ 2) ^ m / m.factorial := by positivity
  have hkey : (a * ‖x‖ ^ 2) ^ m / m.factorial ≤ Real.exp (a * ‖x‖ ^ 2) :=
    Real.pow_div_factorial_le_exp _ harg m
  calc Real.exp (-(a * ‖x‖ ^ 2))
      = (Real.exp (a * ‖x‖ ^ 2))⁻¹ := Real.exp_neg _
    _ ≤ ((a * ‖x‖ ^ 2) ^ m / m.factorial)⁻¹ := inv_anti₀ hlow hkey
    _ = (m.factorial : ℝ) / a ^ m * ‖x‖⁻¹ ^ (2 * m) := by
        have h2 : (a * ‖x‖ ^ 2) ^ m = a ^ m * ‖x‖ ^ (2 * m) := by
          rw [mul_pow, ← pow_mul]
        rw [inv_div, h2, inv_pow, div_mul_eq_div_div, div_eq_mul_inv]

/-- The Gaussian is summable on any discrete integer submodule in finite dimension. -/
theorem summable_rho (L : Submodule ℤ F) [DiscreteTopology L] {s : ℝ} (hs : 0 < s) :
    Summable fun x : L => rho s (x : F) := by
  classical
  set d := Module.finrank ℤ L with hd
  set m := d + 1 with hm
  have hlt : d < 2 * m := by omega
  have hsum : Summable fun x : L => ‖(x : F)‖⁻¹ ^ (2 * m) :=
    ZLattice.summable_norm_pow_inv L (2 * m) hlt
  set a : ℝ := Real.pi / s ^ 2 with ha
  have hapos : 0 < a := by positivity
  set C : ℝ := (m.factorial : ℝ) / a ^ m with hC
  have hCpos : 0 < C := by
    have : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    positivity
  -- Add the mass of the origin to the inverse-power majorant.
  have h2 : Summable fun x : L => if x = 0 then (1 : ℝ) else 0 :=
    summable_of_ne_finset_zero (s := ({0} : Finset L)) (by
      intro x hx
      simp only [Finset.mem_singleton] at hx
      simp [hx])
  refine Summable.of_nonneg_of_le (fun x => rho_nonneg _) (fun x => ?_)
    ((hsum.mul_left C).add h2)
  have hrw : rho s (x : F) = Real.exp (-(a * ‖(x : F)‖ ^ 2)) := by
    rw [rho, ha]
    congr 1
    field_simp
  rw [hrw]
  have hmne : 2 * m ≠ 0 := by omega
  by_cases hx0 : x = 0
  · subst hx0
    simp [zero_pow hmne]
  · have hxE : (x : F) ≠ 0 := by
      simpa [Submodule.coe_eq_zero] using hx0
    rw [hC]
    simpa [hx0] using rho_le_norm_inv_pow (F := F) hapos m hxE

end Discrete

/-- A summable envelope for bounded translates of the Gaussian. -/
lemma rho_add_le (t : ℝ) (u v : F) :
    rho t (u + v) ≤ Real.exp (π * ‖u‖ ^ 2 / t ^ 2) * rho (√2 * t) v := by
  rw [rho, rho, ← Real.exp_add, Real.exp_le_exp, mul_pow, Real.sq_sqrt zero_le_two]
  have h1 : ‖v‖ ≤ ‖u + v‖ + ‖u‖ := by
    simpa [add_sub_cancel_left, norm_neg] using norm_sub_le (u + v) u
  have h2 : ‖v‖ ^ 2 ≤ 2 * ‖u + v‖ ^ 2 + 2 * ‖u‖ ^ 2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg v) h1 2, sq_nonneg (‖u + v‖ - ‖u‖)]
  have ht : 0 ≤ π / t ^ 2 := by positivity
  have key : π / t ^ 2 * ‖v‖ ^ 2 ≤ π / t ^ 2 * (2 * ‖u + v‖ ^ 2 + 2 * ‖u‖ ^ 2) :=
    mul_le_mul_of_nonneg_left h2 ht
  have e1 : -π * ‖u + v‖ ^ 2 / t ^ 2 = -(π / t ^ 2 * ‖u + v‖ ^ 2) := by ring
  have e2 : π * ‖u‖ ^ 2 / t ^ 2 + -π * ‖v‖ ^ 2 / (2 * t ^ 2)
      = π / t ^ 2 * ‖u‖ ^ 2 - (π / t ^ 2 * ‖v‖ ^ 2) / 2 := by ring
  rw [e1, e2]
  linarith

section Theta

variable {n : ℕ} (Γ : Submodule ℤ (E n))

/-- Gaussian mass of `Γ + a`. -/
noncomputable def theta (t : ℝ) (a : E n) : ℝ := ∑' x : Γ, rho t (a + (x : E n))

lemma theta_eq_tsum (t : ℝ) (a : E n) :
    theta Γ t a = ∑' x : Γ, rho t (a + (x : E n)) := by
  unfold theta
  rfl

lemma theta_eq_rhoSet_translate (t : ℝ) (a : E n) :
    theta Γ t a = rhoSet t (translate Γ a) := by
  rw [theta, rhoSet, ← (translateEquiv Γ a).tsum_eq]
  simp only [coe_translateEquiv]

lemma theta_zero_eq_rhoSet (t : ℝ) : theta Γ t 0 = rhoSet t (Γ : Set (E n)) := by
  simp only [theta, rhoSet, zero_add]
  rfl

variable [DiscreteTopology Γ]

/-- The Gaussian weights on a translate of a lattice are summable. -/
theorem summable_rho_translate {t : ℝ} (ht : 0 < t) (a : E n) :
    Summable fun x : Γ => rho t (a + (x : E n)) :=
  Summable.of_nonneg_of_le (fun _ ↦ rho_nonneg _) (fun x ↦ rho_add_le t a x)
    ((summable_rho Γ (by positivity : 0 < √2 * t)).mul_left _)

theorem summable_rho_on_translate {t : ℝ} (ht : 0 < t) (a : E n) :
    Summable fun x : translate Γ a => rho t (x : E n) := by
  rw [← (translateEquiv Γ a).summable_iff]
  convert summable_rho_translate Γ ht a using 1
  exact funext fun x ↦ congrArg (rho t) (coe_translateEquiv Γ a x)

lemma theta_pos {t : ℝ} (ht : 0 < t) (a : E n) : 0 < theta Γ t a := by
  rw [theta]
  exact (rho_pos t _).trans_le
    ((summable_rho_translate Γ ht a).le_tsum 0 (fun x _ ↦ rho_nonneg _))

/-- The Gaussian mass is continuous in the translate. -/
lemma continuous_theta {t : ℝ} (ht : 0 < t) : Continuous (theta Γ t) := by
  rw [continuous_iff_continuousAt]
  intro c₀
  have hs : Metric.ball c₀ 1 ∈ 𝓝 c₀ := Metric.ball_mem_nhds c₀ one_pos
  refine (continuousOn_tsum (f := fun (γ : Γ) (c : E n) ↦ rho t (c + (γ : E n)))
    (u := fun γ : Γ ↦ Real.exp (π * (‖c₀‖ + 1) ^ 2 / t ^ 2) * rho (√2 * t) (γ : E n))
    (fun γ ↦ ((continuous_rho t).comp (continuous_id.add continuous_const)).continuousOn)
    ((summable_rho Γ (by positivity : 0 < √2 * t)).mul_left _) ?_).continuousAt hs
  intro γ c hc
  rw [Real.norm_of_nonneg (rho_nonneg _)]
  refine (rho_add_le t c γ).trans (mul_le_mul_of_nonneg_right ?_ (rho_nonneg _))
  rw [Real.exp_le_exp]
  have hc' : ‖c‖ ≤ ‖c₀‖ + 1 := by
    have := Metric.mem_ball.mp hc
    have h2 := norm_le_norm_add_norm_sub' c c₀
    rw [dist_eq_norm] at this
    linarith
  have : ‖c‖ ^ 2 ≤ (‖c₀‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc' 2
  gcongr

omit [DiscreteTopology Γ] in
/-- The translated mass is invariant under shifting by a lattice point. -/
lemma theta_add_mem {t : ℝ} (c : E n) {γ₀ : E n} (h : γ₀ ∈ Γ) :
    theta Γ t (c + γ₀) = theta Γ t c := by
  unfold theta
  conv_rhs => rw [← (Equiv.addLeft (⟨γ₀, h⟩ : Γ)).tsum_eq]
  refine tsum_congr fun γ ↦ ?_
  simp [add_assoc]

end Theta

end GDD.Gaussian
