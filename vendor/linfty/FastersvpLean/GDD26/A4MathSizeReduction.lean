module

public import FastersvpLean.GDD26.A4MathGS
public import FastersvpLean.GDD26.A4MathCompletion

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
namespace FasterSVP.GDD26.A4Math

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

end FasterSVP.GDD26.A4Math
