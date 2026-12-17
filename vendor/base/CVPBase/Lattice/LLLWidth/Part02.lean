/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Lattice.LLLFuel
import Mathlib.Tactic.Ring

/-!
# Bounding the LLL height by the input numerator widths

Clearing denominators increases each numerator magnitude by at most a factor
of the common denominator. Summing the squared bounds gives a height estimate
that keeps this denominator explicit.
-/

@[expose] public section

namespace CVPBase

/-- Bound the initial height using the bit lengths of the original numerators
and the common denominator of the input matrix. -/
theorem lllHeight_le_of_num_size {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : ℕ)
    (hnum : ∀ i j, (A i j).num.natAbs.size ≤ b) :
    lllHeight A ≤ 1 + (m * n) * (A.den * 2 ^ b) ^ 2 := by
  have hentry (i : Fin m) (j : Fin n) : (A.num i j).natAbs ≤ A.den * 2 ^ b := by
    let q := A i j
    have hrat : (A.num i j : ℚ) * q.den = (q.num : ℚ) * A.den :=
      (div_eq_div_iff (Nat.cast_ne_zero.mpr A.den_ne_zero)
        (Nat.cast_ne_zero.mpr q.den_pos.ne')).mp
        ((A.num_div_den i j).trans (Rat.num_div_den q).symm)
    have hint : A.num i j * (q.den : ℤ) = q.num * (A.den : ℤ) := by
      exact_mod_cast hrat
    have habs : (A.num i j).natAbs * q.den = A.den * q.num.natAbs := by
      rw [mul_comm A.den]
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hint
    have hq : q.num.natAbs < 2 ^ b :=
      (Nat.lt_size_self q.num.natAbs).trans_le (Nat.pow_le_pow_right (by decide) (hnum i j))
    calc
      _ ≤ (A.num i j).natAbs * q.den := Nat.le_mul_of_pos_right _ q.den_pos
      _ = A.den * q.num.natAbs := habs
      _ ≤ _ := Nat.mul_le_mul_left _ hq.le
  rw [lllHeight_eq]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i : Fin m, ∑ _j : Fin n, (A.den * 2 ^ b) ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        Nat.pow_le_pow_left (hentry i j) 2
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring

end CVPBase
