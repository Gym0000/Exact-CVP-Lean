/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Lattice.RationalGS

/-!
# A finite table of rational Gram–Schmidt coordinates

Each step materializes a new column. Its coefficients are computed once
in a vector and reused across the rows. The result agrees entrywise with
the functional table at every step, including steps past the last column.

Adapted from Yiming Gao, `LinftySVP/Preprocessing/RationalGS.lean`,
Apache-2.0. See `NOTICE.md` for upstream credits. These are executable
Lean functions without machine cost bounds.
-/

@[expose] public section

namespace CVPBase
open scoped Matrix

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)

/-- The first `k` Gram–Schmidt steps with columns stored as vectors of rationals. -/
def gsData : ℕ → Vector (Vector ℚ m) n
  | 0 => Vector.replicate n (Vector.replicate m 0)
  | k + 1 =>
    let t := gsData k
    if h : k < n then
      let j : Fin n := ⟨k, h⟩
      let g (i : Fin n) (r : Fin m) := t[i][r]
      let weights := Vector.ofFn fun i : Fin n => (g i ⬝ᵥ A.col j) / (g i ⬝ᵥ g i)
      let u := Vector.ofFn fun r : Fin m =>
        A r j - ∑ i ∈ Finset.Iio j, weights[i] * g i r
      t.set k u h
    else t

/-- Entrywise correctness at every stage, for any matrix including dependent columns. -/
theorem gsData_eq_table (k : ℕ) (j : Fin n) (r : Fin m) :
    (gsData A k)[j][r] = gsTable A k j r := by
  induction k generalizing j r with
  | zero => simp [gsData, gsTable]
  | succ k ih =>
    by_cases hk : k < n
    · simp only [gsData, gsTable, dite_eq_left hk]
      by_cases hj : j.val = k
      · have eq : j = (⟨k, hk⟩ : Fin n) := Fin.ext hj
        subst j
        simp only [Fin.getElem_fin, Vector.getElem_set_self, Vector.getElem_ofFn,
          Function.update_self, orthogonalResidual, Pi.sub_apply, Finset.sum_apply,
          dotComponent, Pi.smul_apply, smul_eq_mul]
        simp only [Fin.getElem_fin] at ih
        simp only [ih, Matrix.col_apply]
      · have hne : j ≠ (⟨k, hk⟩ : Fin n) := fun e => hj (congrArg Fin.val e)
        simp only [Fin.getElem_fin, Vector.getElem_set_ne hk j.isLt (Ne.symm hj),
          Function.update_of_ne hne]
        exact ih j r
    · simpa only [gsData, gsTable, dite_eq_right hk] using ih j r

/-- Unvisited slots still hold the initial zero. -/
theorem gsData_unvisited (k : ℕ) (j : Fin n) (hj : k ≤ j.val) :
    (gsData A k)[j] = Vector.replicate m 0 := by
  induction k with
  | zero => simp [gsData]
  | succ k ih =>
    have hk : k < n := by omega
    rw [gsData, dite_eq_left hk]
    simp only [Fin.getElem_fin, Vector.getElem_set_ne hk j.isLt (by omega : k ≠ j.val)]
    exact ih (by omega)

/-- After the last column, further steps leave the table unchanged. -/
theorem gsData_stable (k : ℕ) (hk : n ≤ k) : gsData A k = gsData A n := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => simpa only [gsData, dite_eq_right (not_lt.mpr hk)] using ih

/-- The fully materialized table has exactly the coordinates of the rational orthogonalization. -/
theorem gsData_eq_rationalGS (j : Fin n) (r : Fin m) :
    (gsData A n)[j][r] = rationalGS A j r :=
  gsData_eq_table A n j r

end CVPBase
