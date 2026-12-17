/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Nat.Size
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Exact integer keys for rational squared distances

For one rectangular matrix and target, a single positive denominator
works for all integer coefficient vectors. This module is mathematical:
a caller generating these keys still has to pay for their computation.
-/

@[expose] public section

namespace CVPBase.Distance
variable {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)

/-- Product of the denominators in the target and the matrix, by row. -/
def denominator : ℕ := ∏ i, (t i).den * ∏ j, (B i j).den

/-- The product is positive even for a matrix with no rows or no columns. -/
theorem denominator_pos : 0 < denominator B t :=
  Finset.prod_pos fun _ _ => Nat.mul_pos (Rat.den_pos _) (Finset.prod_pos fun _ _ => Rat.den_pos _)

/-- The denominators of one row, including its target coordinate, divide the common product
jointly. -/
theorem row_dvd (i : Fin m) :
    (t i).den * (∏ j, (B i j).den) ∣ denominator B t :=
  Finset.dvd_prod_of_mem (fun i => (t i).den * ∏ j, (B i j).den) (Finset.mem_univ i)

/-- Every target coordinate can be cleared using the same denominator. -/
theorem target_dvd (i : Fin m) : (t i).den ∣ denominator B t :=
  (dvd_mul_right ..).trans (row_dvd B t i)

/-- Every matrix entry can be cleared using the same denominator. -/
theorem entry_dvd (i : Fin m) (j : Fin n) : (B i j).den ∣ denominator B t :=
  (Finset.dvd_prod_of_mem (fun j => (B i j).den) (Finset.mem_univ j)).trans
    ((dvd_mul_left ..).trans (row_dvd B t i))

/-- Integer representation of a rational with denominator dividing `d`. -/
def clear (d : ℕ) (q : ℚ) : ℤ := q.num * ↑(d / q.den)

/-- After an exact division, casting the cleared integer recovers the scaled rational. -/
theorem clear_eq {d : ℕ} (q : ℚ) (hd : q.den ∣ d) :
    (clear d q : ℚ) = d * q := by
  have h : (q.den : ℚ) * ↑(d / q.den) = ↑d := by exact_mod_cast Nat.mul_div_cancel' hd
  rw [clear, Int.cast_mul, Int.cast_natCast, ← Rat.mul_den_eq_num, mul_assoc, h, mul_comm]

/-- Exact squared Euclidean distance from `Bz` to the target. -/
def squared (z : Fin n → ℤ) : ℚ :=
  ∑ i, ((∑ j, B i j * (z j : ℚ)) - t i) ^ 2

/-- Score with all arithmetic after preprocessing over the integers. -/
def key (z : Fin n → ℤ) : ℤ :=
  let d := denominator B t
  ∑ i, ((∑ j, clear d (B i j) * z j) - clear d (t i)) ^ 2

/-- Integer scoring scales every squared distance by the same positive square. -/
theorem key_eq (z : Fin n → ℤ) :
    (key B t z : ℚ) = (denominator B t : ℚ) ^ 2 * squared B t z := by
  unfold key squared
  rw [Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Int.cast_pow, Int.cast_sub, Int.cast_sum, clear_eq _ (target_dvd B t i), ← mul_pow,
    mul_sub, Finset.mul_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  rw [Int.cast_mul, clear_eq _ (entry_dvd B t i j), mul_assoc]

/-- Both strict comparisons and ties can be decided with the integer keys. -/
theorem key_le_iff (z y : Fin n → ℤ) :
    key B t z ≤ key B t y ↔ squared B t z ≤ squared B t y := by
  have hd := denominator_pos B t
  rw [← Int.cast_le (R := ℚ), key_eq, key_eq, mul_le_mul_iff_right₀ (by positivity)]

/-- A strict improvement in integer score is exactly a strict improvement in distance. -/
theorem key_lt_iff (z y : Fin n → ℤ) :
    key B t z < key B t y ↔ squared B t z < squared B t y := by
  rw [← not_le, key_le_iff, not_le]

/-- Product length is bounded by the sum of the factor lengths plus one
for the empty product. -/
private theorem prod_size {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∏ i ∈ s, f i).size ≤ 1 + ∑ i ∈ s, (f i).size := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    apply Nat.size_le.mpr
    rw [show 1 + ((f a).size + ∑ i ∈ s, (f i).size) =
      (f a).size + (1 + ∑ i ∈ s, (f i).size) by omega, pow_add]
    exact (Nat.mul_le_mul_right _ (Nat.lt_size_self _).le).trans_lt
      (Nat.mul_lt_mul_of_pos_left (Nat.size_le.mp ih) (by positivity))

/-- The common denominator needs only linearly many bits in the input. -/
theorem denominator_size :
    (denominator B t).size ≤ 1 + ∑ i, ((t i).den.size + (1 + ∑ j, (B i j).den.size)) := by
  refine (prod_size _ _).trans (Nat.add_le_add_left (Finset.sum_le_sum ?_) _)
  intro i _
  apply Nat.size_le.mpr
  rw [pow_add]
  exact (Nat.mul_le_mul_right _ (Nat.lt_size_self _).le).trans_lt
    (Nat.mul_lt_mul_of_pos_left (Nat.size_le.mp (prod_size _ _)) (by positivity))

end CVPBase.Distance
