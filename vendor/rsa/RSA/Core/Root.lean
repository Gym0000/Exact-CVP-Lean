module

public import RSA.Spec.Main
import RSA.SpecFacts.Arithmetic
import Mathlib.Analysis.Real.Sqrt

/-! The integral coordinates and exact box of Proposition 2.1 (§2.1). -/

public section

namespace RSA.Core

open RSA.Spec

@[expose] def A (N : ℕ) : ℕ := N + 1

/-- Integer ceiling of the square root, including zero and perfect squares. -/
@[expose] def ceilSqrt (N : ℕ) : ℕ :=
  if N.sqrt ^ 2 = N then N.sqrt else N.sqrt + 1

theorem ceilSqrt_le_iff (N k : ℕ) : ceilSqrt N ≤ k ↔ N ≤ k ^ 2 := by
  unfold ceilSqrt
  split
  · rename_i hs
    calc N.sqrt ≤ k ↔ N.sqrt ^ 2 ≤ k ^ 2 := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).symm
         _ ↔ N ≤ k ^ 2 := by rw [hs]
  · rename_i hs
    constructor
    · intro hk
      exact (Nat.lt_succ_sqrt' N).le.trans (Nat.pow_le_pow_left hk 2)
    · intro hk
      by_contra! h
      have hle : k ≤ N.sqrt := by omega
      exact hs <| le_antisymm (Nat.sqrt_le' N) (hk.trans (Nat.pow_le_pow_left hle 2))

theorem ceilSqrt_eq_natCeil (N : ℕ) : ceilSqrt N = ⌈Real.sqrt (N : ℝ)⌉₊ := by
  apply eq_of_forall_ge_iff
  intro k
  rw [ceilSqrt_le_iff, Nat.ceil_le, Real.sqrt_le_iff]
  simp only [Nat.cast_nonneg, true_and]
  norm_cast

@[expose] def Y (N : ℕ) : ℕ := 3 * ceilSqrt N
@[expose] def U (N X : ℕ) : ℕ := X * Y N

/-- Natural quotient in the RSA congruence. The other two coordinates are signed. -/
@[expose] noncomputable def x₀ (p q e : ℕ) : ℕ :=
  (e * privExp p q e - 1) / phi p q

@[expose] def y₀ (p q : ℕ) : ℤ := -((p : ℤ) + q)

@[expose] noncomputable def u₀ (p q e : ℕ) : ℤ := 1 + (x₀ p q e : ℤ) * y₀ p q

theorem ed_eq_one_add {ε c : ℚ} {p q e : ℕ} (hv : Valid ε c p q e) :
    e * privExp p q e = 1 + x₀ p q e * phi p q := by
  obtain ⟨hd, _, hm, _⟩ := RSA.SpecFacts.privExp_correct_unique hv
  have he := hv.2.2.2.2.1
  have hpos : 1 ≤ e * privExp p q e := one_le_mul_of_one_le_of_one_le (by omega) hd
  rw [x₀, Nat.div_mul_cancel hm.symm.dvd']
  omega

theorem x₀_bounds {ε c : ℚ} {p q e : ℕ} (hv : Valid ε c p q e) :
    1 ≤ x₀ p q e ∧ x₀ p q e < privExp p q e := by
  have heq := ed_eq_one_add hv
  obtain ⟨hd, _, _, _⟩ := RSA.SpecFacts.privExp_correct_unique hv
  obtain ⟨_, _, _, _, he, heφ, _, _, _⟩ := hv
  constructor
  · by_contra! h
    rw [show x₀ p q e = 0 by omega, zero_mul, add_zero] at heq
    have := Nat.mul_le_mul_left e hd
    rw [mul_one, heq] at this
    omega
  · by_contra! h
    have h₁ := Nat.mul_lt_mul_of_pos_right heφ hd
    have h₂ := Nat.mul_le_mul_right (phi p q) h
    rw [mul_comm (phi p q)] at h₁
    omega

theorem x₀_coprime {ε c : ℚ} {p q e : ℕ} (hv : Valid ε c p q e) :
    Nat.Coprime (x₀ p q e) (privExp p q e) := by
  apply Nat.Coprime.of_dvd_right (dvd_mul_left (privExp p q e) e)
  rw [ed_eq_one_add hv, Nat.coprime_add_mul_left_right]
  simp

theorem root_graph (p q e : ℕ) : (x₀ p q e : ℤ) * y₀ p q - u₀ p q e + 1 = 0 := by
  unfold u₀
  ring

theorem root_fbar {ε c : ℚ} {p q e : ℕ} (hv : Valid ε c p q e) :
    (A (p * q) : ℤ) * x₀ p q e + u₀ p q e = (e : ℤ) * privExp p q e := by
  have hp := hv.1.one_le
  have hq := hv.2.1.one_le
  have hφ : (phi p q : ℤ) = A (p * q) + y₀ p q := by
    simp [phi, A, y₀, Nat.cast_sub hp, Nat.cast_sub hq]
    ring
  have h := congrArg (Nat.cast : ℕ → ℤ) (ed_eq_one_add hv)
  push_cast at h
  rw [hφ] at h
  unfold u₀
  linarith only [h]

theorem abs_y₀ (p q : ℕ) : |y₀ p q| = (p : ℤ) + q := by
  rw [y₀, abs_neg, abs_of_nonneg (by positivity)]

theorem abs_y₀_le {ε c : ℚ} {p q e : ℕ} (hv : Valid ε c p q e) :
    |y₀ p q| ≤ (Y (p * q) : ℤ) := by
  obtain ⟨_, _, hpq, hbal, _⟩ := hv
  have hp : p ≤ (p * q).sqrt := Nat.le_sqrt.mpr (Nat.mul_le_mul_left p hpq.le)
  have hs : (p * q).sqrt ≤ ceilSqrt (p * q) := by unfold ceilSqrt; split <;> omega
  have hsum : p + q ≤ Y (p * q) := by unfold Y; omega
  rw [abs_y₀]
  exact_mod_cast hsum

theorem abs_u₀_le {ε c : ℚ} {p q e X : ℕ} (hv : Valid ε c p q e)
    (hX : privExp p q e ≤ X) : |u₀ p q e| ≤ (U (p * q) X : ℤ) := by
  have hx := x₀_bounds hv
  have hy := abs_y₀_le hv
  rw [abs_y₀] at hy
  have hxX : (x₀ p q e : ℤ) ≤ X := by exact_mod_cast hx.2.le.trans hX
  have hprod := mul_le_mul hxX hy (by positivity) (Nat.cast_nonneg X)
  have hx₁ : (1 : ℤ) ≤ x₀ p q e := by exact_mod_cast hx.1
  have hp₁ : (1 : ℤ) ≤ p := by exact_mod_cast hv.1.one_le
  have hpos : (1 : ℤ) ≤ (x₀ p q e : ℤ) * (p + q) :=
    one_le_mul_of_one_le_of_one_le hx₁ (by linarith [Nat.cast_nonneg (α := ℤ) q])
  simp only [U, Nat.cast_mul, u₀, y₀, mul_neg, abs_le]
  constructor <;> linarith

end RSA.Core
