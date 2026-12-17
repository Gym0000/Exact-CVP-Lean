/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Lattice.RationalGS
public import CVPBase.Lattice.Determinant

/-!
# Prefix Gram determinants and squared Gram–Schmidt lengths

The product formula for a matrix allows dependent columns. A ratio of
two adjacent Gram determinants requires a nonzero denominator. Identifying
both determinants with intrinsic squared covolumes additionally requires
the new column to extend the independent prefix.
-/

@[expose] public section

namespace CVPBase
open scoped Matrix

variable {ι : Type*} [Fintype ι] {n k : ℕ} (A : Matrix ι (Fin n) ℚ)

/-- The Gram determinant of the first `k` columns, with value one at the empty prefix. -/
noncomputable def prefixGramDet (k : ℕ) (hk : k ≤ n) : ℚ :=
  ((prefixMatrix A k hk)ᵀ * prefixMatrix A k hk).det

/-- The determinant of the empty Gram matrix is one. -/
@[simp] theorem prefixGramDet_zero : prefixGramDet A 0 (Nat.zero_le n) = 1 :=
  Matrix.det_isEmpty

/-- An appended column contributes precisely the squared length of its projection.
This also applies if an earlier column was dependent. -/
theorem prefixGramDet_succ (h : k < n) :
    prefixGramDet A (k + 1) h = prefixGramDet A k h.le * gsLengthSq A ⟨k, h⟩ := by
  unfold prefixGramDet
  rw [← gram_det_reindex (prefixMatrix A (k + 1) h)
    (finSumFinEquiv : Fin k ⊕ Fin 1 ≃ Fin (k + 1)), prefixMatrix_succ, gram_det_fromCols,
    Matrix.det_fin_one, columnLattice_prefixMatrix, gsLengthSq, rationalGS_eq_projectAway]
  rfl

/-- Every prefix Gram determinant is a product of rational squared lengths. -/
theorem prefixGramDet_eq_prod (hk : k ≤ n) :
    prefixGramDet A k hk = ∏ i : Fin k, gsLengthSq A (Fin.castLE hk i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prefixGramDet_succ A hk, ih (Nat.le_of_lt hk), Fin.prod_univ_castSucc]
    rfl

/-- Gram–Schmidt computes the Gram determinant even for a redundant rectangular presentation. -/
theorem gram_det_eq_prod_gsLengthSq :
    (Aᵀ * A).det = ∏ j, gsLengthSq A j := by
  have he : Fin.castLE (le_refl n) = id := funext (Fin.castLE_refl _)
  simpa only [prefixGramDet, prefixMatrix, he, Matrix.submatrix_id_id, id_eq] using
    prefixGramDet_eq_prod A (le_refl n)

/-- All squared lengths are positive exactly when the columns are independent. -/
theorem linearIndependent_iff_gsLengthSq_pos :
    LinearIndependent ℚ A.col ↔ ∀ j, 0 < gsLengthSq A j := by
  rw [← gram_det_ne_zero_iff, gram_det_eq_prod_gsLengthSq, Finset.prod_ne_zero_iff]
  exact ⟨fun h j => (gsLengthSq_nonneg A j).lt_of_ne (h j (Finset.mem_univ j)).symm,
    fun h j _ => (h j).ne'⟩

/-- The ratio of adjacent Gram determinants gives the next squared length as long
as the earlier columns are independent. The next length may be zero. -/
theorem gsLengthSq_eq_gram_ratio (j : Fin n)
    (h : LinearIndependent ℚ (prefixMatrix A j.val j.isLt.le).col) :
    gsLengthSq A j = prefixGramDet A (j.val + 1) j.isLt /
      prefixGramDet A j.val j.isLt.le := by
  have hz : prefixGramDet A j.val j.isLt.le ≠ 0 := gram_det_ne_zero_iff.mpr h
  rw [eq_div_iff hz, prefixGramDet_succ A j.isLt, mul_comm]

/-- An independent prefix generates a lattice with this squared covolume. -/
theorem covolumeSq_prefixLattice (hk : k ≤ n) (h : LinearIndependent ℚ (prefixMatrix A k hk).col) :
    covolumeSq (prefixLattice A k) = prefixGramDet A k hk := by
  simpa only [columnLattice_prefixMatrix, prefixGramDet] using covolumeSq_columnLattice h

/-- The intrinsic ratio formula only needs independence through the current column. -/
theorem gsLengthSq_eq_covolumeSq_ratio (j : Fin n)
    (h : LinearIndependent ℚ (prefixMatrix A (j.val + 1) j.isLt).col) :
    gsLengthSq A j = covolumeSq (prefixLattice A (j.val + 1)) /
      covolumeSq (prefixLattice A j.val) := by
  have prev : LinearIndependent ℚ (prefixMatrix A j.val j.isLt.le).col :=
    linearIndependent_prefixMatrix h (Nat.le_succ j.val)
  rw [covolumeSq_prefixLattice A _ h, covolumeSq_prefixLattice A _ prev]
  exact gsLengthSq_eq_gram_ratio A j prev

/-- The product of all squared lengths of a basis is the exact squared covolume. -/
theorem covolumeSq_eq_prod_gsLengthSq (h : LinearIndependent ℚ A.col) :
    covolumeSq (columnLattice A) = ∏ j, gsLengthSq A j :=
  (covolumeSq_columnLattice h).trans (gram_det_eq_prod_gsLengthSq A)

end CVPBase
