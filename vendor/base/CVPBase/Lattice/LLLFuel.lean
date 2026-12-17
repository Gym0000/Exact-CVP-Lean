/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Lattice.LLLPotential
public import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A computable initial budget for LLL

The budget uses the bit length of one plus the sum of squares of the
cleared input entries. It requires no determinants, real logarithms or
knowledge of an intermediate basis. Three strict factors of 3/4 more
than halve the potential. One final pass checks that no violation remains.

The potential method follows the SVP development of Yiming Gao, Apache-2.0.
See `NOTICE.md`.
-/

@[expose] public section

namespace CVPBase
open scoped Matrix

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)

/-- One plus the sum of squares after clearing the input once with its common denominator. -/
def lllHeight : ℕ :=
  let D : ℚ := A.den
  1 + ∑ r, ∑ j, (D * A r j).num.natAbs ^ 2

/-- A uniform budget of complete size-reduction and adjacent-pair search passes. -/
def lllFuel : ℕ := 3 * ((lllHeight A).size * n * n + 1)

/-- The height uses the integer numerator matrix from Mathlib. -/
theorem lllHeight_eq : lllHeight A = 1 + ∑ r, ∑ j, (A.num r j).natAbs ^ 2 := rfl

/-- Squared length can only decrease when the earlier directions are removed. -/
theorem gsLengthSq_le_col (j : Fin n) : gsLengthSq A j ≤ A.col j ⬝ᵥ A.col j := by
  rw [gsLengthSq, rationalGS_eq_projectAway]
  exact le_of_le_of_eq (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    mul_self_nonneg _)) (dotProduct_projectAway_add _ _)

/-- Each squared length, after scaling by the original denominator squared,
is bounded by the same integer height. -/
theorem scaled_gsLengthSq_le (j : Fin n) :
    (A.den : ℚ) ^ 2 * gsLengthSq A j ≤ (lllHeight A : ℚ) := by
  apply (mul_le_mul_of_nonneg_left (gsLengthSq_le_col A j) (sq_nonneg (A.den : ℚ))).trans
  have hentry (r : Fin m) : (A.den : ℚ) ^ 2 * (A r j * A r j) =
      (((A.num r j).natAbs ^ 2 : ℕ) : ℚ) := by
    have he := (div_eq_iff (Nat.cast_ne_zero.mpr A.den_ne_zero)).mp (A.num_div_den r j)
    rw [← pow_two, ← mul_pow, mul_comm (A.den : ℚ), ← he,
      ← Int.cast_natCast, Nat.cast_pow (α := ℤ), Int.natAbs_sq, Int.cast_pow]
  change (A.den : ℚ) ^ 2 * (∑ r, A r j * A r j) ≤ _
  rw [Finset.mul_sum, lllHeight_eq]
  simp_rw [hentry]
  rw [← Nat.cast_sum, Nat.cast_le]
  exact le_trans (Finset.sum_le_sum fun r _ =>
    Finset.single_le_sum (f := fun i => (A.num r i).natAbs ^ 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) (Nat.le_add_left _ _)

/-- Every scaled prefix is a product of the corresponding scaled squared lengths. -/
theorem scaledPrefix_eq_prod (i : Fin n) :
    scaledPrefix A.den A i = ∏ j : Fin (i.val + 1),
      (A.den : ℚ) ^ 2 * gsLengthSq A (Fin.castLE i.isLt j) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul, scaledPrefix, prefixGramDet_eq_prod]

/-- The potential of the original matrix is bounded by the height to the square of its width. -/
theorem lllPotential_le_height :
    lllPotential A.den A ≤ (lllHeight A : ℚ) ^ (n * n) := by
  have h1 : 1 ≤ (lllHeight A : ℚ) := by
    exact_mod_cast (show 1 ≤ lllHeight A by rw [lllHeight_eq]; omega)
  have bound (i : Fin n) : scaledPrefix A.den A i ≤ (lllHeight A : ℚ) ^ n := by
    rw [scaledPrefix_eq_prod]
    calc
      _ ≤ ∏ _j : Fin (i.val + 1), (lllHeight A : ℚ) :=
        Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (sq_nonneg _) (gsLengthSq_nonneg A _))
          (fun _ _ => scaled_gsLengthSq_le A _)
      _ ≤ _ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_pow_right₀ h1 i.isLt
  calc
    _ ≤ ∏ _i : Fin n, (lllHeight A : ℚ) ^ n := by
      unfold lllPotential
      apply Finset.prod_le_prod₀ _ (fun i _ => bound i)
      intro i _
      rw [scaledPrefix_eq_prod]
      exact Finset.prod_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (gsLengthSq_nonneg A _)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]

/-- The initial potential fits strictly below the threshold for the executable budget.
This includes the empty product, for which the initial potential equals one. -/
theorem lllPotential_lt_fuel : lllPotential A.den A < (4 / 3 : ℚ) ^ lllFuel A := by
  have h : (lllHeight A : ℚ) < 2 ^ (lllHeight A).size := by
    exact_mod_cast Nat.lt_size_self (lllHeight A)
  apply (lllPotential_le_height A).trans_lt
  calc
    _ ≤ ((2 : ℚ) ^ (lllHeight A).size) ^ (n * n) :=
      pow_le_pow_left₀ (by positivity) h.le _
    _ < (2 : ℚ) ^ ((lllHeight A).size * n * n + 1) := by
      rw [← pow_mul, ← Nat.mul_assoc, pow_succ]
      exact lt_mul_of_one_lt_right (by positivity) (by norm_num)
    _ ≤ _ := by
      rw [lllFuel, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

end CVPBase
