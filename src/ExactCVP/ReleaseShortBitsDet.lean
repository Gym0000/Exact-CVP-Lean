import ExactCVP.ReleaseShortBitsMinor

/-!
# Determinant and solution bounds in terms of the rational fields

A permutation uses each column once. Giving each column its own exponent
lets us charge the total numerator width just once, and a right-hand side
of size at most 2 ^ u costs only u extra bits.
-/

namespace CVPRelease.ShortBits

open Spec CVPBase.Distance

variable {m n u : ℕ}

/-- The permutation expansion with a different magnitude bound for each column. -/
theorem det_le_columns (M : Basis n n) (b : Fin n → ℕ)
    (h : ∀ i j, |M i j| ≤ 2 ^ b j) :
    |M.det| ≤ (n.factorial : ℚ) * 2 ^ (∑ j, b j) := by
  let a : AbsoluteValue ℚ ℚ := AbsoluteValue.abs
  change a M.det ≤ _
  rw [Matrix.det_apply]
  refine (a.sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (2 : ℚ) ^ (∑ j, b j) := by
      apply Finset.sum_le_sum
      intro σ _
      rw [a.map_units_int_smul, a.map_prod, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod₀ (fun _ _ => a.nonneg _) (fun j _ => h (σ j) j)
    _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]

/-- The permutation count takes at most a square in the exponent. -/
theorem factorial_le_dyadic (n : ℕ) : n.factorial ≤ 2 ^ (n * n) := by
  rw [pow_mul]
  exact (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)

/-- A rational has magnitude bounded by the bit width of its numerator alone. -/
theorem rat_abs_le (q : ℚ) : |q| ≤ 2 ^ q.num.natAbs.size := by
  have hd : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  have eq : q = (q.num : ℚ) / q.den := (Rat.num_div_den q).symm
  calc
    |q| = |(q.num : ℚ) / q.den| := congrArg abs eq
    _ ≤ |(q.num : ℚ)| := by
      rw [abs_div, abs_of_nonneg (zero_le_one.trans hd)]
      exact div_le_self (abs_nonneg _) hd
    _ ≤ _ := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast (Nat.lt_size_self q.num.natAbs).le

/-- Binary payload width. Zero has an empty payload in the wire format. -/
def width (k : ℕ) : ℕ := if k = 0 then 0 else k.log2 + 1

theorem width_eq (k : ℕ) : width k = k.size := by
  unfold width
  split
  · subst k
    rfl
  · rename_i hk
    exact Nat.le_antisymm (Nat.lt_size.mpr (Nat.log2_self_le hk))
      (Nat.size_le.mpr Nat.lt_log2_self)

/-- Add natural numbers in index order with ordinary natural arithmetic. -/
def sumNat (f : Fin n → ℕ) : ℕ := (List.ofFn f).foldr Nat.add 0

theorem sumNat_eq (f : Fin n → ℕ) : sumNat f = ∑ i, f i := List.sum_ofFn

variable (A : Basis m n)

/-- Total numerator width of a column. -/
def colBits (j : Fin n) : ℕ := sumNat fun i => width (A i j).num.natAbs

theorem colBits_eq (j : Fin n) : colBits A j = ∑ i, (A i j).num.natAbs.size := by
  simp only [colBits, sumNat_eq, width_eq]

/-- Sum of the unsigned numerator widths in the matrix. -/
def numBits : ℕ := sumNat (colBits A)

theorem numBits_eq : numBits A = ∑ j, colBits A j := sumNat_eq _

/-- Sum of the denominator widths in the matrix. -/
def denBits : ℕ := sumNat fun j => sumNat fun i => width (A i j).den

theorem denBits_eq : denBits A = ∑ j, ∑ i, (A i j).den.size := by
  simp only [denBits, sumNat_eq, width_eq]

/-- The basis contribution to the exponent in the solution bound. -/
def basisExponent : ℕ := denBits A + n * n + numBits A

theorem entry_le_col (i : Fin m) (j : Fin n) : |A i j| ≤ 2 ^ colBits A j := by
  rw [colBits_eq]
  apply (rat_abs_le _).trans
  exact pow_le_pow_right₀ (by norm_num)
    (Finset.single_le_sum (f := fun k => (A k j).num.natAbs.size)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

/-- Multiplying the input denominators adds their widths, also for empty products. -/
theorem denominator_le : denominator A 0 ≤ 2 ^ denBits A := by
  rw [← prod_colDen, denBits_eq, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
  intro j _
  rw [colDen_eq, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun _ _ => (Nat.lt_size_self _).le)

/-- Cramer's numerator replaces one column. Its original bit budget is
still available for the right-hand side, in addition to the extra u bits. -/
theorem det_update_le (r : Fin n ↪ Fin m) (y : Fin m → ℚ) (j : Fin n)
    (hy : ∀ i, |y i| ≤ 2 ^ (colBits A j + u)) :
    |((A.submatrix r id).updateCol j (y ∘ r)).det| ≤
      (2 : ℚ) ^ (n * n + (numBits A + u)) := by
  let b (k : Fin n) := colBits A k + if k = j then u else 0
  have hb : ∑ k, b k = numBits A + u := by
    simp [b, Finset.sum_add_distrib, numBits_eq]
  have h (i k : Fin n) : |((A.submatrix r id).updateCol j (y ∘ r)) i k| ≤ 2 ^ b k := by
    by_cases hk : k = j
    · subst k
      rw [Matrix.updateCol_self, Function.comp_apply]
      simpa [b] using hy (r i)
    · rw [Matrix.updateCol_ne hk]
      simpa only [b, ite_eq_right hk, Nat.add_zero, Matrix.submatrix_apply, id_eq]
        using entry_le_col A (r i) k
  refine (det_le_columns _ b h).trans ?_
  rw [hb, pow_add _ (n * n)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast factorial_le_dyadic n

/-- The bound for one solution coordinate can use its own column budget. -/
theorem solution_abs_le_column (hA : LinearIndependent ℚ A.col) (x : Fin n → ℚ) (j : Fin n)
    (hx : ∀ i, |A.mulVec x i| ≤ 2 ^ (colBits A j + u)) :
    |x j| ≤ 2 ^ (basisExponent A + u) := by
  obtain ⟨r, hr⟩ := exists_minor A hA
  refine (cramer_bound A r hr x j).trans ?_
  rw [basisExponent, Nat.add_assoc, Nat.add_assoc, pow_add _ (denBits A)]
  exact mul_le_mul (by exact_mod_cast denominator_le A)
    (det_update_le A r _ j hx) (abs_nonneg _) (by positivity)

/-- A rectangular rational system with bounded right-hand side has bounded
solution coordinates. This estimate also applies to nonintegral solutions. -/
theorem solution_abs_le (hA : LinearIndependent ℚ A.col) (x : Fin n → ℚ)
    (hx : ∀ i, |A.mulVec x i| ≤ 2 ^ u) (j : Fin n) :
    |x j| ≤ 2 ^ (basisExponent A + u) := by
  apply solution_abs_le_column A hA x j
  intro i
  exact (hx i).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))

/-- Normalizing the right-hand side reduces any positive rational radius
to the unit case. In particular this covers radii strictly below one. -/
theorem solution_abs_le_scaled (hA : LinearIndependent ℚ A.col) (x : Fin n → ℚ)
    {R : ℚ} (hR : 0 < R) (hx : ∀ i, |A.mulVec x i| ≤ R) (j : Fin n) :
    |x j| ≤ 2 ^ basisExponent A * R := by
  have h (i : Fin m) : |A.mulVec (R⁻¹ • x) i| ≤ 2 ^ (0 : ℕ) := by
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv,
      abs_of_pos hR, pow_zero, inv_mul_le_iff₀ hR, mul_one]
    exact hx i
  have b := solution_abs_le A hA _ h j
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hR, Nat.add_zero,
    inv_mul_le_iff₀ hR, mul_comm R] at b
  exact b

end CVPRelease.ShortBits
