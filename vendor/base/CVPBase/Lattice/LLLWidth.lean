/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Lattice.LLLWidth.Part01
import CVPBase.Lattice.LLLWidth.Part02
import Mathlib.Tactic.Ring

/-!
# An input-width bound for the LLL pass budget

Bounds on the bit lengths of the original numerators and denominators give
a bound on the bit length of the initial height after clearing denominators.
This bounds the number of complete passes for matrices of any rank.
-/

@[expose] public section

namespace CVPBase

/-- Bound the LLL pass budget by the matrix dimensions and a common bit bound
on the numerator magnitudes and denominators of its entries. -/
theorem lllFuel_le_of_size {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : ℕ)
    (hnum : ∀ i j, (A i j).num.natAbs.size ≤ b)
    (hden : ∀ i j, (A i j).den.size ≤ b) :
    lllFuel A ≤ 3 * (((2 * b + 1) * (m * n + 1)) * n * n + 1) := by
  let N := m * n
  let E := 2 * b * (N + 1)
  have hsquare : (A.den * 2 ^ b) ^ 2 ≤ 2 ^ E := by
    calc
      _ ≤ (2 ^ (b * N) * 2 ^ b) ^ 2 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (matrix_den_le_pow_of_size A b hden)) 2
      _ = 2 ^ E := by
        rw [← pow_add, ← pow_mul]
        congr 1
        unfold E
        ring
  have hpos : 0 < 2 ^ E := Nat.pow_pos Nat.zero_lt_two
  have hsize : (lllHeight A).size ≤ (2 * b + 1) * (N + 1) := by
    apply Nat.size_le.mpr
    calc
      lllHeight A ≤ 1 + N * (A.den * 2 ^ b) ^ 2 := lllHeight_le_of_num_size A b hnum
      _ ≤ 1 + N * 2 ^ E := Nat.add_le_add_left (Nat.mul_le_mul_left N hsquare) 1
      _ ≤ (N + 1) * 2 ^ E := by
        rw [add_mul, one_mul, add_comm 1]
        exact Nat.add_le_add_left hpos _
      _ < 2 ^ (N + 1) * 2 ^ E := Nat.mul_lt_mul_of_pos_right (N + 1).lt_two_pow_self hpos
      _ = 2 ^ ((2 * b + 1) * (N + 1)) := by
        rw [← pow_add]
        congr 1
        unfold E
        ring
  unfold lllFuel
  exact Nat.mul_le_mul_left 3
    (Nat.add_le_add_right (Nat.mul_le_mul_right n (Nat.mul_le_mul_right n hsize)) 1)

end CVPBase
