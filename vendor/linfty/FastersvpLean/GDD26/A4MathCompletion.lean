module

public import FastersvpLean.GDD26.PreprocessingLemmas

@[expose] public section


/-!
# GDD26 Appendix A.4: primitive completion and preservation of fixed prefixes

## Modelling notes

Matrices act on coefficient column vectors, as in `Problem`. Integer changes of basis
are mapped entrywise into the rationals. Unimodularity means that the determinant is
an integer unit; no algorithm or encoding bound for the completion is asserted here.
The prefix preservation statements require equality of the fixed columns and therefore
apply to arbitrary changes of the suffix, including its integer column operations and
size reduction against the prefix.
-/

noncomputable section

namespace FasterSVP.GDD26

/-- **Proposition 3.2, Appendix A.4:** "The prefix is kept fixed throughout, so its Gram–Schmidt vectors are
preserved." -/
theorem gs_eq_of_prefix_eq {m d : ℕ} {A B : Matrix (Fin m) (Fin d) ℚ}
    {j : Fin d} (h : ∀ i ≤ j, col A i = col B i) : gs A j = gs B j := by
  classical
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    unfold gs
    rw [InnerProductSpace.gramSchmidt_def, InnerProductSpace.gramSchmidt_def, h j le_rfl]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hij : i < j := Finset.mem_Iio.mp hi
    have heq := ih i hij (fun k hk => h k (hk.trans hij.le))
    change gs A i = gs B i at heq
    rw [show InnerProductSpace.gramSchmidt ℝ (fun k => toE (col A k)) i =
      InnerProductSpace.gramSchmidt ℝ (fun k => toE (col B k)) i from heq]

/-- An integer matrix viewed as a rational matrix. -/
def intMatrixRat {r s : ℕ} (U : Matrix (Fin r) (Fin s) ℤ) : Matrix (Fin r) (Fin s) ℚ :=
  U.map (Int.castRingHom ℚ)

/-- **Proposition 3.2, Appendix A.4:** "Replacing the remaining basis by
this completion fixes the selected vector while preserving a basis of Γ,". -/
theorem intMatrixRat_mulVec {r s : ℕ} (U : Matrix (Fin r) (Fin s) ℤ)
    (z : Fin s → ℤ) :
    (intMatrixRat U).mulVec (fun i => (z i : ℚ)) =
      fun i => ((U.mulVec z i : ℤ) : ℚ) := by
  ext i
  simp [intMatrixRat, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]

/-- **Proposition 3.2, Appendix A.4:** "Replacing the remaining basis by
this completion fixes the selected vector while preserving a basis of Γ,". -/
theorem lattice_mul_intMatrix_subset {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (U : Matrix (Fin d) (Fin d) ℤ) : lattice (A * intMatrixRat U) ⊆ lattice A := by
  rintro v ⟨z, rfl⟩
  refine ⟨U.mulVec z, ?_⟩
  change A.mulVec (fun i => ((U.mulVec z i : ℤ) : ℚ)) =
    (A * intMatrixRat U).mulVec (fun i => (z i : ℚ))
  rw [← Matrix.mulVec_mulVec, intMatrixRat_mulVec]

/-- **Proposition 3.2, Appendix A.4:** "Replacing the remaining basis by
this completion fixes the selected vector while preserving a basis of Γ,". -/
theorem sameLattice_mul_intMatrix_of_inverse {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (U V : Matrix (Fin d) (Fin d) ℤ) (hUV : U * V = 1) :
    SameLattice (A * intMatrixRat U) A := by
  apply Set.Subset.antisymm (lattice_mul_intMatrix_subset A U)
  have hRat : intMatrixRat U * intMatrixRat V = 1 := by
    simp only [intMatrixRat, ← Matrix.map_mul, hUV]
    ext i j
    simp [Matrix.one_apply]
  have h := lattice_mul_intMatrix_subset (A * intMatrixRat U) V
  rwa [Matrix.mul_assoc, hRat, Matrix.mul_one] at h

/-- **Proposition 3.2, Appendix A.4:** "Replacing the remaining basis by
this completion fixes the selected vector while preserving a basis of Γ,". -/
theorem sameLattice_mul_intMatrix {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (U : Matrix (Fin d) (Fin d) ℤ) (hU : IsUnit U.det) :
    SameLattice (A * intMatrixRat U) A := by
  apply sameLattice_mul_intMatrix_of_inverse A U U⁻¹
  exact Matrix.mul_nonsing_inv U hU

/-- **Proposition 3.2, Appendix A.4:** "Replacing the remaining basis by
this completion fixes the selected vector while preserving a basis of Γ,". -/
theorem fullColRank_mul_intMatrix {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (hA : FullColRank A) (U : Matrix (Fin d) (Fin d) ℤ) (hU : IsUnit U.det) :
    FullColRank (A * intMatrixRat U) := by
  have hdet : IsUnit (intMatrixRat U).det := by
    change IsUnit (U.map fun x => (x : ℚ)).det
    rw [← Int.cast_det]
    exact hU.map (Int.castRingHom ℚ)
  have hinjA : Function.Injective A.mulVec := by
    apply Matrix.mulVec_injective_iff.mpr
    exact hA
  apply (Matrix.mulVec_injective_iff (M := A * intMatrixRat U)).mp
  intro x y hxy
  apply (Matrix.mulVec_injective_of_det_ne_zero hdet.ne_zero)
  apply hinjA
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  exact hxy

/-- **Proposition 3.2, Appendix A.4:** "Replacing the remaining basis by
this completion fixes the selected vector while preserving a basis of Γ,". -/
theorem col_mul_intMatrix {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (U : Matrix (Fin d) (Fin d) ℤ) (j : Fin d) :
    col (A * intMatrixRat U) j = A.mulVec (fun i => (U i j : ℚ)) := by
  ext i
  simp [col, intMatrixRat, Matrix.mul_apply, Matrix.mulVec, dotProduct]

end FasterSVP.GDD26
