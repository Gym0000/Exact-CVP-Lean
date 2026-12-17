/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Arithmetic.SquaredDistance

/-! # Bit widths of integer squared-distance keys -/

@[expose] public section

namespace CVPBase.Distance

/-- The absolute product needs at most the sum of the two magnitude widths. -/
theorem mul_size (x y : ℤ) :
    (x * y).natAbs.size ≤ x.natAbs.size + y.natAbs.size := by
  apply Nat.size_le.mpr
  rw [Int.natAbs_mul, pow_add]
  exact (Nat.mul_le_mul_right _ (Nat.lt_size_self _).le).trans_lt
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self _) (Nat.two_pow_pos _))

/-- A sum of signed integers needs at most the individual bit bound plus the bit length of
the number of terms. -/
theorem sum_size {n w : ℕ} (f : Fin n → ℤ) (hf : ∀ j, (f j).natAbs.size ≤ w) :
    (∑ j, f j).natAbs.size ≤ n.size + w := by
  apply Nat.size_le.mpr
  rw [pow_add]
  calc
    _ ≤ ∑ j, (f j).natAbs := Int.natAbs_sum_le _ _
    _ ≤ ∑ _ : Fin n, 2 ^ w := Finset.sum_le_sum fun i _ => (Nat.size_le.mp (hf i)).le
    _ = n * 2 ^ w := by simp
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self n) (Nat.two_pow_pos _)

/-- Clearing a rational adds at most the width of the common multiple to the numerator
width. -/
theorem clear_size (d : ℕ) (q : ℚ) :
    (clear d q).natAbs.size ≤ q.num.natAbs.size + d.size := by
  refine (mul_size ..).trans (Nat.add_le_add_left ?_ _)
  rw [Int.natAbs_natCast]
  exact Nat.size_le_size (Nat.div_le_self ..)

/-- Sum of squared row residuals for integer data. The outer index is
the ambient dimension, independent of the number of candidates. -/
def intSquared {m n : ℕ} (A : Fin m → Fin n → ℤ) (u : Fin m → ℤ) (z : Fin n → ℤ) : ℤ :=
  ∑ i, ((∑ j, A i j * z j) - u i) ^ 2

/-- Every contribution to the score is nonnegative. -/
theorem intSquared_nonneg {m n : ℕ} (A : Fin m → Fin n → ℤ) (u : Fin m → ℤ)
    (z : Fin n → ℤ) : 0 ≤ intSquared A u z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The width of an integer score grows logarithmically in both dimensions. -/
theorem intSquared_size {m n g v : ℕ} (A : Fin m → Fin n → ℤ) (u : Fin m → ℤ)
    (z : Fin n → ℤ) (matrix : ∀ i j, (A i j).natAbs.size ≤ g)
    (target : ∀ i, (u i).natAbs.size ≤ g) (coeff : ∀ j, (z j).natAbs.size ≤ v) :
    (intSquared A u z).natAbs.size ≤ m.size + 2 * (n.size + (g + v) + 1) := by
  unfold intSquared
  apply sum_size
  intro i
  let row := fun j => A i j * z j
  have elem (j : Fin n) : (row j).natAbs.size ≤ g + v :=
    (mul_size ..).trans (Nat.add_le_add (matrix i j) (coeff j))
  have dot := sum_size row elem
  have tg := (target i).trans (by omega : g ≤ n.size + (g + v))
  have residual : ((∑ j, row j) - u i).natAbs.size ≤ n.size + (g + v) + 1 := by
    apply Nat.size_le.mpr
    rw [pow_succ]
    have ha := Nat.size_le.mp dot
    have hb := Nat.size_le.mp tg
    have := Int.natAbs_sub_le (∑ j, row j) (u i)
    omega
  rw [sq, two_mul]
  exact (mul_size ..).trans (Nat.add_le_add residual residual)

variable {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)

/-- One bound for a whole table. Only the maximum coefficient width
enters the score size. The row count of the candidate table is absent. -/
def keyWidth (numeratorBits coefficientBits : ℕ) :=
  m.size + 2 * (n.size + (numeratorBits + (denominator B t).size + coefficientBits) + 1)

/-- Exact arithmetic allows negative coefficients and zero coordinates. -/
theorem key_size (z : Fin n → ℤ) {g v : ℕ}
    (matrix : ∀ i j, (B i j).num.natAbs.size ≤ g) (target : ∀ i, (t i).num.natAbs.size ≤ g)
    (coeff : ∀ j, (z j).natAbs.size ≤ v) :
    (key B t z).natAbs.size ≤ keyWidth B t g v := by
  let d := denominator B t
  exact intSquared_size (g := g + d.size) (fun i j => clear d (B i j))
    (fun i => clear d (t i)) z
    (fun i j => (clear_size ..).trans (Nat.add_le_add_right (matrix i j) _))
    (fun i => (clear_size ..).trans (Nat.add_le_add_right (target i) _)) coeff

end CVPBase.Distance
