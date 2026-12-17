module

public import RSA.Spec.Main
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Prime.Basic

import Mathlib.Data.Int.ModEq
import RSA.SpecFacts.Arithmetic

/-! # Computing the least positive RSA inverse -/

public section

namespace RSA.Verify

open RSA.Spec (phi privExp Valid)

/-- The arithmetic assumptions on a balanced RSA input. -/
@[expose] def Std (p q e : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * p ∧
    1 < e ∧ e < phi p q ∧ Nat.Coprime e (phi p q)

theorem Std.of_valid {ε c : ℚ} {p q e : ℕ} (h : Valid ε c p q e) : Std p q e := by
  obtain ⟨hp, hq, hpq, hbal, he, heφ, hc, _, _⟩ := h
  exact ⟨hp, hq, hpq, hbal, he, heφ, hc⟩

/-- Reduce the extended Euclidean coefficient of `e` modulo `(p - 1) * (q - 1)`. -/
@[expose] def privExpCompute (p q e : ℕ) : ℕ :=
  (Nat.gcdA e (phi p q) % (phi p q : ℤ)).toNat

theorem privExpCompute_spec {p q e : ℕ} (hc : Nat.Coprime e (phi p q))
    (hφ : 1 < phi p q) :
    1 ≤ privExpCompute p q e ∧ privExpCompute p q e < phi p q ∧
      e * privExpCompute p q e ≡ 1 [MOD phi p q] := by
  let r := Nat.gcdA e (phi p q) % (phi p q : ℤ)
  have hφpos : (0 : ℤ) < (phi p q : ℤ) := by exact_mod_cast (Nat.zero_lt_of_lt hφ)
  have hcast : (privExpCompute p q e : ℤ) = r :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hφpos.ne')
  have hrlt : r < (phi p q : ℤ) := Int.emod_lt_of_pos _ hφpos
  have hdlt : privExpCompute p q e < phi p q := by
    rw [← hcast] at hrlt
    exact_mod_cast hrlt
  have hbez : (e : ℤ) * Nat.gcdA e (phi p q) ≡ 1 [ZMOD (phi p q : ℤ)] := by
    simpa only [hc.gcd_eq_one, Nat.cast_one] using Int.gcd_a_modEq e (phi p q)
  have hr : r ≡ Nat.gcdA e (phi p q) [ZMOD (phi p q : ℤ)] := Int.mod_modEq _ _
  have hmod : e * privExpCompute p q e ≡ 1 [MOD phi p q] := by
    rw [← Int.natCast_modEq_iff, Nat.cast_mul, Nat.cast_one, hcast]
    exact (hr.mul_left (e : ℤ)).trans hbez
  refine ⟨?_, hdlt, hmod⟩
  by_contra h
  have hd0 : privExpCompute p q e = 0 := by omega
  simp [hd0, Nat.ModEq, Nat.mod_eq_of_lt hφ] at hmod

theorem privExpCompute_eq_privExp {p q e : ℕ} (h : Std p q e) :
    privExpCompute p q e = privExp p q e := by
  obtain ⟨_, _, _, _, he, heφ, hc⟩ := h
  obtain ⟨hdpos, hdlt, hmod⟩ := privExpCompute_spec hc (he.trans heφ)
  have hex : ∃ d, 0 < d ∧ e * d ≡ 1 [MOD phi p q] := ⟨_, hdpos, hmod⟩
  have hspec : e * privExp p q e ≡ 1 [MOD phi p q] := by
    rw [privExp, dite_eq_left hex]
    exact (Nat.find_spec hex).2
  have hfindLt := (RSA.SpecFacts.privExp_le_positive_inverse hdpos hmod).trans_lt hdlt
  exact (Nat.ModEq.cancel_left_of_coprime hc.symm (hmod.trans hspec.symm)).eq_of_lt_of_lt
    hdlt hfindLt

theorem privExp_spec {p q e : ℕ} (h : Std p q e) :
    1 ≤ privExp p q e ∧ privExp p q e < phi p q ∧
      e * privExp p q e ≡ 1 [MOD phi p q] := by
  have ⟨_, _, _, _, he, heφ, hc⟩ := h
  rw [← privExpCompute_eq_privExp h]
  exact privExpCompute_spec hc (he.trans heφ)

end RSA.Verify
