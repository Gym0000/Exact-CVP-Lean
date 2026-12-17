module

public import CvprVendor.GDD26.A4MathGS
public import CvprVendor.GDD26.A4MathCompletion

@[expose] public section


/-!
# Existence of exact integer size reduction in Appendix A.4

## Modelling notes

The matrix is rational and columns generate their integer lattice. Integers are
chosen by rounding real Gram–Schmidt coefficients. This is a mathematical
existence proof, without an implementation or resource bound. The resulting
integer change of basis is unit upper triangular, so it preserves the lattice
and every Gram–Schmidt vector.
-/

noncomputable section
namespace CvprFasterSVP.GDD26.A4Math

open InnerProductSpace

/-- **Proposition 3.2, proof in Appendix A.4:** "After choosing the next vector, size reduce it
against the fixed prefix." The coefficient of a column along its own GS vector
is exactly the squared GS length. -/
theorem inner_col_gs_self {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℚ) (j : Fin d) :
    inner ℝ (toE (col B j)) (gs B j) = ‖gs B j‖ ^ 2 := by
  have horth := gramSchmidt_mem_prefix_orthogonal (fun a => toE (col B a)) j
  have hsub := gramSchmidt_sub_mem_prefixSpan (fun a => toE (col B a)) j
  have he := (Submodule.mem_orthogonal' _ _).mp horth _ hsub
  change inner ℝ (gs B j) (toE (col B j) - gs B j) = 0 at he
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at he
  rw [real_inner_comm]
  linarith

/-- **Proposition 3.2, proof in Appendix A.4:** "The prefix is kept fixed throughout, so its Gram–Schmidt vectors are
preserved." A combination supported before an index is orthogonal to its GS vector. -/
theorem inner_correction_gs_eq_zero {m d r : ℕ}
    (B : Matrix (Fin m) (Fin d) ℚ) (z : Fin d → ℤ)
    (hz : ∀ a, r ≤ a.val → z a = 0) (i : Fin d) (hi : r ≤ i.val) :
    inner ℝ (toE (B.mulVec (fun a => (z a : ℚ)))) (gs B i) = 0 := by
  rw [toE_mulVec, sum_inner]
  apply Finset.sum_eq_zero
  intro a _
  rw [real_inner_smul_left]
  by_cases ha : a.val < r
  · have hlt : a < i := by change a.val < i.val; omega
    have he : inner ℝ (toE (col B a)) (gs B i) = 0 := by
      rw [real_inner_comm]
      exact gramSchmidt_inv_triangular ℝ (fun a => toE (col B a)) hlt
    rw [he, mul_zero]
  · simp [hz a (by omega)]

/-- **Proposition 3.2, proof in Appendix A.4:** "After choosing the next vector, size reduce it
against the fixed prefix." Rounding and subtracting one integer column multiple
reduces that Gram–Schmidt coefficient, including a zero GS vector. -/
theorem exists_integer_column_step {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℚ)
    (v : Fin m → ℚ) (j : Fin d) :
    ∃ a : ℤ, 2 * |inner ℝ (toE (v - (a : ℚ) • col B j)) (gs B j)| ≤ ‖gs B j‖ ^ 2 := by
  by_cases hj : gs B j = 0
  · exact ⟨0, by simp [hj]⟩
  let b := inner ℝ (toE v) (gs B j)
  let q := ‖gs B j‖ ^ 2
  have hq : 0 < q := sq_pos_of_pos (norm_pos_iff.mpr hj)
  refine ⟨round (b / q), ?_⟩
  rw [toE_sub, toE_smul, inner_sub_left, real_inner_smul_left, inner_col_gs_self]
  change 2 * |b - (round (b / q) : ℝ) * q| ≤ q
  have hround := abs_sub_round (b / q)
  have he : b - (round (b / q) : ℝ) * q =
      (b / q - (round (b / q) : ℝ)) * q := by field_simp
  rw [he, abs_mul, abs_of_pos hq]
  nlinarith

/-- **Proposition 3.2, proof in Appendix A.4:** "After choosing the next vector, size reduce it
against the fixed prefix." Backward rounding produces an integer correction
supported in the first `r` columns and reduces all coefficients in that prefix. -/
theorem exists_reduced_column {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℚ)
    (r : ℕ) (hr : r ≤ d) (v : Fin m → ℚ) :
    ∃ z : Fin d → ℤ,
      (∀ a, r ≤ a.val → z a = 0) ∧
      ∀ i : Fin d, i.val < r →
        2 * |inner ℝ (toE (v - B.mulVec (fun a => (z a : ℚ)))) (gs B i)| ≤
          ‖gs B i‖ ^ 2 := by
  classical
  induction r generalizing v with
  | zero =>
      exact ⟨0, by simp, fun i hi => by omega⟩
  | succ r ih =>
      let j : Fin d := ⟨r, by omega⟩
      obtain ⟨a, ha⟩ := exists_integer_column_step B v j
      obtain ⟨z, hz, hred⟩ := ih (by omega) (v - (a : ℚ) • col B j)
      let z' : Fin d → ℤ := z + Pi.single j a
      have hcorrection : B.mulVec (fun b => (z' b : ℚ)) =
          B.mulVec (fun b => (z b : ℚ)) + (a : ℚ) • col B j := by
        have he : (fun b => (z' b : ℚ)) = (fun b => (z b : ℚ)) + Pi.single j (a : ℚ) := by
          ext b
          by_cases hb : b = j <;> simp [z', hb]
        rw [he, Matrix.mulVec_add, Matrix.mulVec_single]
        ext b
        simp [col, Matrix.col_apply, mul_comm]
      refine ⟨z', ?_, ?_⟩
      · intro b hb
        have hbj : b ≠ j := by intro he; subst b; dsimp [j] at hb; omega
        simp [z', hz b (by omega), hbj]
      · intro i hi
        rw [hcorrection]
        have he : v - (B.mulVec (fun b => (z b : ℚ)) + (a : ℚ) • col B j) =
            (v - (a : ℚ) • col B j) - B.mulVec (fun b => (z b : ℚ)) := by abel
        rw [he]
        by_cases hir : i.val < r
        · exact hred i hir
        · have hij : i = j := Fin.ext (by dsimp [j]; omega)
          subst i
          rw [toE_sub, inner_sub_left, inner_correction_gs_eq_zero B z hz j (by exact le_rfl),
            sub_zero]
          exact ha

/-- **Proposition 3.2, proof in Appendix A.4:** "The prefix is kept fixed throughout, so its Gram–Schmidt vectors are
preserved." Integer combinations of earlier columns belong to the earlier real span. -/
theorem correction_mem_prefixSpan {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℚ)
    (j : Fin d) (z : Fin d → ℤ) (hz : ∀ a, j.val ≤ a.val → z a = 0) :
    toE (B.mulVec (fun a => (z a : ℚ))) ∈
      Submodule.span ℝ ((fun a => toE (col B a)) '' Set.Iio j) := by
  rw [toE_mulVec]
  apply Submodule.sum_mem
  intro a _
  by_cases ha : a < j
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
  · simp [hz a (by exact le_of_not_gt ha)]

/-- **Proposition 3.2, proof in Appendix A.4:** "The prefix is kept fixed throughout, so its Gram–Schmidt vectors are
preserved." Simultaneous triangular changes by earlier columns preserve every GS vector. -/
theorem gs_eq_of_triangular_corrections {m d : ℕ}
    (B C : Matrix (Fin m) (Fin d) ℚ) (z : Fin d → Fin d → ℤ)
    (hz : ∀ j a, j.val ≤ a.val → z j a = 0)
    (hcol : ∀ j, col C j = col B j - B.mulVec (fun a => (z j a : ℚ))) :
    ∀ j, gs C j = gs B j := by
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
      symm
      apply gramSchmidt_eq_of_span_eq (fun a => toE (col B a))
        (fun a => toE (col C a)) j
      · rw [← span_gramSchmidt_Iio ℝ (fun a => toE (col B a)),
          ← span_gramSchmidt_Iio ℝ (fun a => toE (col C a))]
        congr 1
        ext v
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ⟨a, ha, ih a ha⟩
        · rintro ⟨a, ha, rfl⟩
          exact ⟨a, ha, (ih a ha).symm⟩
      · rw [← toE_sub, hcol, sub_sub_cancel]
        exact correction_mem_prefixSpan B j (z j) (hz j)

/-- **Proposition 3.2, proof in Appendix A.4:** "After choosing the next vector, size reduce it
against the fixed prefix." "Later operations preserve each selected Gram–Schmidt vector, proving the geometric conclusion of Proposition 3.2."
Every rational basis admits integer size reduction preserving its lattice and all
its Gram–Schmidt vectors. This is a pure existence statement. -/
theorem exists_sizeReduced_same_gs {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℚ) :
    ∃ C : Matrix (Fin m) (Fin d) ℚ, SameLattice C B ∧ SizeReduced C ∧
      ∀ j, gs C j = gs B j := by
  classical
  choose z hz hred using (fun j : Fin d => exists_reduced_column B j.val j.isLt.le (col B j))
  let U : Matrix (Fin d) (Fin d) ℤ := 1 - (Matrix.of fun i j => z j i)
  have hdiag : ∀ j, U j j = 1 := by intro j; simp [U, hz j j le_rfl]
  have hupper : U.IsUpperTriangular := by
    intro i j hij
    have hne : i ≠ j := hij.ne'
    simp [U, hne, hz j i hij.le]
  have hdet : IsUnit U.det := by
    rw [Matrix.det_of_isUpperTriangular hupper]
    simp [hdiag]
  let C := B * intMatrixRat U
  have hcol : ∀ j, col C j = col B j - B.mulVec (fun a => (z j a : ℚ)) := by
    intro j
    ext r
    simp [C, U, col, intMatrixRat, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      mul_sub, Finset.sum_sub_distrib, Matrix.one_apply]
  have hgs := gs_eq_of_triangular_corrections B C z hz hcol
  refine ⟨C, sameLattice_mul_intMatrix B U hdet, ?_, hgs⟩
  intro i j hij
  rw [hgs i, hcol j]
  exact hred j i hij

end CvprFasterSVP.GDD26.A4Math
