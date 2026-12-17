/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Selection.BatchCost
import Mathlib.Tactic.Ring

/-!
# Growth of the charged time bound with the candidate count

Fix the matrix dimensions and the two input bit bounds. The budget for
one candidate supplies a uniform constant for every nonempty table.
-/

public section

namespace CVPBase.Selection.Batch

open CVPBase.Distance

private theorem rate_le_scaled {w r t : ℕ} (hw : w + 2 ≤ (r + 2) * t) (ht : 0 < t) :
    Row.rate w ≤ Row.rate r * t ^ 2 := by
  have expand (a : ℕ) : Row.rate a = (a + 2) ^ 2 + 13 := by
    unfold Row.rate
    ring
  rw [expand, expand, Nat.add_mul, ← mul_pow]
  exact Nat.add_le_add (Nat.pow_le_pow_left hw _) (Nat.le_mul_of_pos_right _ (Nat.pow_pos ht))

/-- The singleton budget pays for the fixed setup and halt. Each extra bit
of the candidate count adds at most four bits to the width used by the scorer. -/
theorem cost_le_singleton_mul (m n N g v : ℕ) (hN : 1 ≤ N) :
    cost m n N g v ≤ cost m n 1 g v * N * (N.size + 1) ^ 2 := by
  have width_le : compactWidth 0 m n N g v + 2 ≤
      (compactWidth 0 m n 1 g v + 2) * (N.size + 1) := by
    have four : 4 ≤ compactWidth 0 m n 1 g v + 2 := by unfold compactWidth; omega
    have scaled := Nat.mul_le_mul_right N.size four
    rw [Nat.mul_succ]
    unfold compactWidth at scaled ⊢
    omega
  let a := m * (9 * n + 16) + 26
  have count : N * a + 8 ≤ (1 * a + 8) * N := by
    rw [one_mul, Nat.add_mul, Nat.mul_comm N a]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hN) _
  have work := Nat.mul_le_mul count (rate_le_scaled width_le (Nat.succ_pos _))
  have halt : 1 ≤ N * (N.size + 1) ^ 2 := Nat.mul_pos hN (Nat.pow_pos (Nat.succ_pos _))
  refine (Nat.add_le_add work halt).trans_eq ?_
  unfold cost a
  ring

/-- With fixed dimensions and operand widths, the charged time budget grows
at most linearly in the number of candidates times the square of its bit length. -/
theorem exists_cost_bound (m n g v : ℕ) :
    ∃ C : ℕ, ∀ N : ℕ, 1 ≤ N → cost m n N g v ≤ C * N * (N.size + 1) ^ 2 :=
  ⟨cost m n 1 g v, fun N => cost_le_singleton_mul m n N g v⟩

end CVPBase.Selection.Batch
