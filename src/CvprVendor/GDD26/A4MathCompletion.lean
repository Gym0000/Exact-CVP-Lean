module

public import CvprVendor.GDD26.PreprocessingLemmas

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

namespace CvprFasterSVP.GDD26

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

/-- **Proposition 3.2, Appendix A.4:** "The prefix is kept fixed throughout, so its Gram–Schmidt vectors are
preserved." -/
theorem gs_eq_of_prefix_fixed {m d : ℕ} {A B : Matrix (Fin m) (Fin d) ℚ}
    {r : ℕ} (h : ∀ j : Fin d, j.val < r → col A j = col B j)
    (j : Fin d) (hj : j.val < r) : gs A j = gs B j := by
  apply gs_eq_of_prefix_eq
  intro i hij
  exact h i (lt_of_le_of_lt hij hj)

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

/-- **Proposition 3.2, Appendix A.4:** "Divide the output coefficient vector by the gcd of its
coordinates. This shortens the vector and makes it primitive." -/
theorem norm_primitiveCoeffs_le {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (z : Fin d → ℤ) (hz : z ≠ 0) :
    norm (A.mulVec (fun i => (primitiveCoeffs z i : ℚ))) ≤
      norm (A.mulVec (fun i => (z i : ℚ))) := by
  apply Real.sqrt_le_sqrt
  exact_mod_cast normSq_primitiveCoeffs_le A z hz

/-- **Proposition 3.2, Appendix A.4:** "Divide the output coefficient vector by the gcd of its
coordinates. This shortens the vector and makes it primitive." -/
theorem primitiveCoeffs_ne_zero {d : ℕ} (z : Fin d → ℤ) (hz : z ≠ 0) :
    primitiveCoeffs z ≠ 0 := by
  intro hp
  apply hz
  rw [gcd_smul_primitiveCoeffs z, hp, smul_zero]

/-- **Proposition 3.2, Appendix A.4:** "Successive extended-gcd operations
give a unimodular completion with polynomial description length."
This theorem asserts the mathematical existence of a completion; it makes no
claim about its encoding length. -/
theorem primitive_exists_basis {d : ℕ} (hd : 1 ≤ d) (z : Fin d → ℤ)
    (hz : Finset.univ.gcd z = 1) :
    ∃ b : Module.Basis (Fin d) ℤ (Fin d → ℤ), b ⟨0, by omega⟩ = z := by
  classical
  obtain ⟨c, hc⟩ := Finset.gcd_eq_sum_mul Finset.univ z
  let f : (Fin d → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun x => ∑ i, c i * x i
      map_add' := by intro x y; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring }
  have hf : f z = 1 := by
    change ∑ i, c i * z i = 1
    simpa [hz, mul_comm] using hc.symm
  let e : (ℤ × LinearMap.ker f) ≃ₗ[ℤ] (Fin d → ℤ) :=
    { toFun := fun p => p.1 • z + p.2
      invFun := fun x => (f x, ⟨x - f x • z, by
        change f (x - f x • z) = 0
        rw [map_sub, map_smul, hf]
        simp⟩)
      left_inv := by
        rintro ⟨a, x⟩
        apply Prod.ext
        · change f (a • z + ↑x) = a
          rw [map_add, map_smul, hf, x.property]
          simp
        · apply Subtype.ext
          change a • z + ↑x - f (a • z + ↑x) • z = ↑x
          rw [map_add, map_smul, hf, x.property]
          simp
      right_inv := by intro x; simp
      map_add' := by
        rintro ⟨a, x⟩ ⟨b, y⟩
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]
        abel
      map_smul' := by
        rintro a ⟨b, x⟩
        simp [smul_add, mul_smul] }
  let b := ((Module.Basis.singleton Unit ℤ).prod (Module.Free.chooseBasis ℤ (LinearMap.ker f))).map e
  have hcard : Fintype.card (Unit ⊕ Module.Free.ChooseBasisIndex ℤ (LinearMap.ker f)) = d := by
    rw [← Module.finrank_eq_card_basis b]
    simp
  let g := Fintype.equivFinOfCardEq hcard
  let j : Fin d := ⟨0, by omega⟩
  let g' := g.trans (Equiv.swap (g (Sum.inl ())) j)
  have hg : g' (Sum.inl ()) = j := by simp [g']
  refine ⟨b.reindex g', ?_⟩
  have hg' : g'.symm j = Sum.inl () := by rw [← hg]; simp
  rw [Module.Basis.reindex_apply]
  change b (g'.symm j) = z
  rw [hg']
  simp [b, e]

/-- **Proposition 3.2, Appendix A.4:** "Successive extended-gcd operations
give a unimodular completion with polynomial description length."
The determinant is a unit of `ℤ`; the first column is the selected primitive vector. -/
theorem primitive_exists_unimodular {d : ℕ} (hd : 1 ≤ d) (z : Fin d → ℤ)
    (hz : Finset.univ.gcd z = 1) :
    ∃ U : Matrix (Fin d) (Fin d) ℤ, IsUnit U.det ∧
      ∀ i, U i ⟨0, by omega⟩ = z i := by
  classical
  obtain ⟨b, hb⟩ := primitive_exists_basis hd z hz
  let std := Pi.basisFun ℤ (Fin d)
  refine ⟨std.toMatrix b, ?_, ?_⟩
  · have h := std.toMatrix_mul_toMatrix_flip b
    have hdet := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩
  · intro i
    simp [Module.Basis.toMatrix_apply, std, hb]

/-- **Proposition 3.2, Appendix A.4:** "Divide the output coefficient vector by the gcd of its
coordinates. This shortens the vector and makes it primitive. Successive extended-gcd operations
give a unimodular completion with polynomial description length."
Only the existence of the integer completion is asserted. -/
theorem primitiveCoeffs_exists_unimodular {d : ℕ} (hd : 1 ≤ d) (z : Fin d → ℤ)
    (hz : z ≠ 0) :
    ∃ U : Matrix (Fin d) (Fin d) ℤ, IsUnit U.det ∧
      ∀ i, U i ⟨0, by omega⟩ = primitiveCoeffs z i :=
  primitive_exists_unimodular hd _ (gcd_primitiveCoeffs_eq_one z hz)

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

/-- Extend a suffix change of basis by the identity on the first `i` columns. -/
def suffixChange (i : ℕ) {d : ℕ} (U : Matrix (Fin d) (Fin d) ℤ) :
    Matrix (Fin (i + d)) (Fin (i + d)) ℤ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (1 : Matrix (Fin i) (Fin i) ℤ) 0 0 U)

/-- **Proposition 3.2, Appendix A.4:** "Apply ordinary LLL to the projected suffix that remains to be selected, lift
the resulting integer column operations to the original basis,". -/
theorem suffixChange_isUnit {i d : ℕ} (U : Matrix (Fin d) (Fin d) ℤ)
    (hU : IsUnit U.det) : IsUnit (suffixChange i U).det := by
  simpa only [suffixChange, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, one_mul] using hU

/-- **Proposition 3.2, Appendix A.4:** "The prefix is kept fixed throughout, so its Gram–Schmidt vectors are
preserved." -/
theorem col_suffixChange_prefix {m i d : ℕ} (B : Matrix (Fin m) (Fin (i + d)) ℚ)
    (U : Matrix (Fin d) (Fin d) ℤ) (j : Fin i) :
    col (B * intMatrixRat (suffixChange i U)) (j.castAdd d) = col B (j.castAdd d) := by
  ext r
  simp [col, Matrix.mul_apply, Fin.sum_univ_add, intMatrixRat, suffixChange,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]

/-- **Proposition 3.2, Appendix A.4:** "Replacing the remaining basis by
this completion fixes the selected vector while preserving a basis of Γ,". -/
theorem col_suffixChange_suffix {m i d : ℕ} (B : Matrix (Fin m) (Fin (i + d)) ℚ)
    (U : Matrix (Fin d) (Fin d) ℤ) (j : Fin d) :
    col (B * intMatrixRat (suffixChange i U)) (j.natAdd i) =
      Matrix.mulVec (fun (r : Fin m) (c : Fin d) => B r (c.natAdd i))
        (fun k => (U k j : ℚ)) := by
  ext r
  simp [col, Matrix.mul_apply, Fin.sum_univ_add, intMatrixRat, suffixChange,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mulVec, dotProduct]

/-- **Proposition 3.2, Appendix A.4:** "The prefix is kept fixed throughout, so its Gram–Schmidt vectors are
preserved." -/
theorem gs_suffixChange_prefix {m i d : ℕ} (B : Matrix (Fin m) (Fin (i + d)) ℚ)
    (U : Matrix (Fin d) (Fin d) ℤ) (j : Fin i) :
    gs (B * intMatrixRat (suffixChange i U)) (j.castAdd d) = gs B (j.castAdd d) := by
  apply gs_eq_of_prefix_eq
  intro k hk
  have hki : k.val < i := lt_of_le_of_lt hk j.isLt
  have heq : k = (⟨k.val, hki⟩ : Fin i).castAdd d := by rfl
  rw [heq]
  exact col_suffixChange_prefix B U _

/-- **Proposition 3.2, Appendix A.4:** "Divide the output coefficient vector by the gcd of its
coordinates. This shortens the vector and makes it primitive. Successive extended-gcd operations
give a unimodular completion with polynomial description length. Replacing the remaining basis by
this completion fixes the selected vector while preserving a basis of Γ,".
The completion acts only on the suffix; the fixed prefix columns and GS vectors are preserved. -/
theorem suffix_primitive_completion {m i d : ℕ} (hd : 1 ≤ d)
    (B : Matrix (Fin m) (Fin (i + d)) ℚ) (hB : FullColRank B)
    (z : Fin d → ℤ) (hz : z ≠ 0) :
    ∃ C : Matrix (Fin m) (Fin (i + d)) ℚ,
      SameLattice C B ∧ FullColRank C ∧
      (∀ j : Fin i, col C (j.castAdd d) = col B (j.castAdd d)) ∧
      (∀ j : Fin i, gs C (j.castAdd d) = gs B (j.castAdd d)) ∧
      col C ((⟨0, by omega⟩ : Fin d).natAdd i) =
        Matrix.mulVec (fun (r : Fin m) (c : Fin d) => B r (c.natAdd i))
          (fun k => (primitiveCoeffs z k : ℚ)) := by
  obtain ⟨U, hU, hfirst⟩ := primitiveCoeffs_exists_unimodular hd z hz
  refine ⟨B * intMatrixRat (suffixChange i U),
    sameLattice_mul_intMatrix B _ (suffixChange_isUnit U hU),
    fullColRank_mul_intMatrix B hB _ (suffixChange_isUnit U hU),
    col_suffixChange_prefix B U, gs_suffixChange_prefix B U, ?_⟩
  rw [col_suffixChange_suffix]
  congr 1
  funext k
  rw [hfirst k]

end CvprFasterSVP.GDD26
