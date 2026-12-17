import ExactCVP.ReleaseWire
import ExactCVP.ReleaseGridMatrix
import CVPBase.Arithmetic.SquaredDistance
import Mathlib

/-!
# A common denominator for maximal minors

Choose original rows spanning the row space. Clearing each column by the
product of its denominators spends the common denominator of the entire
input just once in the determinant. Cramer's rule then bounds any solution
without knowing its coordinates in advance.
-/

namespace CVPRelease.ShortBits

open Spec CVPBase.Distance

variable {m n : ℕ} (A : Basis m n)

/-- Full column rank supplies a nonsingular square system of original equations. -/
theorem exists_minor (hA : LinearIndependent ℚ A.col) :
    ∃ r : Fin n ↪ Fin m, (A.submatrix r id).det ≠ 0 := by
  obtain ⟨κ, f, hf, hspan, hlin⟩ := exists_linearIndependent' ℚ A.row
  let : Fintype κ := Fintype.ofInjective f hf
  have hcard : Fintype.card κ = n := by
    rw [← finrank_span_eq_card hlin, hspan, ← A.rank_eq_finrank_span_row,
      A.rank_eq_finrank_span_cols, finrank_span_eq_card hA, Fintype.card_fin]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let r : Fin n ↪ Fin m := ⟨f ∘ e, hf.comp e.injective⟩
  have hrow : LinearIndependent ℚ (A.submatrix r id).row := hlin.comp e e.injective
  exact ⟨r, ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hrow)).ne_zero⟩

/-- A factor of the common denominator covering a whole column, including
the rows omitted in a given minor. -/
def colDen (j : Fin n) : ℕ := (List.ofFn fun i => (A i j).den).prod

theorem colDen_eq (j : Fin n) : colDen A j = ∏ i, (A i j).den := List.prod_ofFn

theorem prod_colDen : (∏ j, colDen A j) = denominator A 0 := by
  simp only [colDen_eq, denominator, Pi.zero_apply, Rat.den_zero, one_mul]
  exact Finset.prod_comm

/-- An integer matrix whose determinant equals the rational minor times
the single common denominator. -/
def clearedMinor (r : Fin n ↪ Fin m) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => clear (colDen A j) (A (r.toFun i) j)

theorem clearedMinor_det (r : Fin n ↪ Fin m) :
    ((clearedMinor A r).det : ℚ) = denominator A 0 * (A.submatrix r id).det := by
  rw [Int.cast_det, ← prod_colDen, Nat.cast_prod, ← Matrix.det_mul_row]
  congr 1
  ext i j
  apply clear_eq
  rw [colDen_eq]
  exact Finset.dvd_prod_of_mem (fun k => (A k j).den) (Finset.mem_univ (r i))

/-- Every nonzero maximal minor has absolute value at least the reciprocal
of the same input denominator. -/
theorem minor_lower (r : Fin n ↪ Fin m) (hr : (A.submatrix r id).det ≠ 0) :
    1 ≤ (denominator A 0 : ℚ) * |(A.submatrix r id).det| := by
  have hd : (0 : ℚ) < denominator A 0 := by exact_mod_cast denominator_pos A 0
  have hne : (clearedMinor A r).det ≠ 0 := by
    have h : ((clearedMinor A r).det : ℚ) ≠ 0 :=
      (clearedMinor_det A r).symm ▸ mul_ne_zero hd.ne' hr
    exact_mod_cast h
  rw [← abs_of_pos hd, ← abs_mul, ← clearedMinor_det, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hne

/-- Cramer's identity in a form with no inverse or division. -/
theorem det_replace (M : Basis n n) (x : Fin n → ℚ) (j : Fin n) :
    (M.updateCol j (M.mulVec x)).det = M.det * x j := by
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
    Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]

/-- The common denominator converts an upper bound on the replaced
determinant directly into a bound for the chosen coordinate. -/
theorem cramer_bound (r : Fin n ↪ Fin m) (hr : (A.submatrix r id).det ≠ 0)
    (x : Fin n → ℚ) (j : Fin n) :
    |x j| ≤ (denominator A 0 : ℚ) *
      |((A.submatrix r id).updateCol j (A.mulVec x ∘ r)).det| := by
  have eq : A.mulVec x ∘ r = (A.submatrix r id).mulVec x := rfl
  rw [eq, det_replace, abs_mul, ← mul_assoc]
  exact le_mul_of_one_le_left (abs_nonneg _) (minor_lower A r hr)

end CVPRelease.ShortBits
