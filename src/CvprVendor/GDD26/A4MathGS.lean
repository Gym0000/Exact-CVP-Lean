module

public import CvprVendor.GDD26.Problem
public import CvprVendor.GDD26.A4MathProjection

@[expose] public section


/-!
# Gram–Schmidt realization and size reduction in GDD26, Appendix A.4

## Modelling notes

The general real inner product lemmas characterize Gram–Schmidt by its
orthogonal residual in the span of the earlier columns. This gives invariance
under adding any real linear combination of earlier columns and specializes to
integer size reduction. The rational matrix corollaries use exactly `toE`,
`gs`, and `norm` from the project's API. No algorithm or resource bound is
assumed in these geometric lemmas. The explicit projector is identified with
the Gram–Schmidt residual, so its rational vector norm equals the selected
Gram–Schmidt norm without any algorithmic assumption.
-/

noncomputable section
open Submodule
open InnerProductSpace
namespace CvprFasterSVP.GDD26.A4Math
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ}
/-- **Proposition 3.2, proof in Appendix A.4:** "The prefix is kept fixed throughout, so its Gram–Schmidt vectors are
preserved." -/
theorem gramSchmidt_sub_mem_prefixSpan (f : Fin n → E) (j : Fin n) :
    f j - gramSchmidt ℝ f j ∈ Submodule.span ℝ (f '' Set.Iio j) := by
  rw [gramSchmidt_def]
  simp only [sub_sub_cancel]
  simp_rw [Submodule.starProjection_singleton]
  apply Submodule.sum_mem
  intro a ha
  apply Submodule.smul_mem
  rw [← span_gramSchmidt_Iio ℝ f j]
  exact Submodule.subset_span ⟨a, Finset.mem_Iio.mp ha, rfl⟩

/-- **Proposition 3.2, proof in Appendix A.4:** "The prefix is kept fixed throughout, so its Gram–Schmidt vectors are
preserved." -/
theorem gramSchmidt_mem_prefix_orthogonal (f : Fin n → E) (j : Fin n) :
    gramSchmidt ℝ f j ∈ (Submodule.span ℝ (f '' Set.Iio j))ᗮ := by
  apply (Submodule.mem_orthogonal' _ _).2
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩
    exact gramSchmidt_inv_triangular ℝ f ha
  | zero => simp
  | add x y hx hy ihx ihy => simp [inner_add_right, ihx, ihy]
  | smul a x hx ih => simp [inner_smul_right, ih]

/-- **Proposition 3.2, proof in Appendix A.4:** "The prefix is kept fixed throughout, so its Gram–Schmidt vectors are
preserved." -/
theorem gramSchmidt_eq_of_residual (f : Fin n → E) (j : Fin n) (y : E)
    (hsub : f j - y ∈ Submodule.span ℝ (f '' Set.Iio j))
    (hy : y ∈ (Submodule.span ℝ (f '' Set.Iio j))ᗮ) : gramSchmidt ℝ f j = y := by
  let P := Submodule.span ℝ (f '' Set.Iio j)
  have hdiff : gramSchmidt ℝ f j - y ∈ P := by
    convert (P.sub_mem hsub (gramSchmidt_sub_mem_prefixSpan f j)) using 1; abel
  have horth : gramSchmidt ℝ f j - y ∈ Pᗮ := Pᗮ.sub_mem (gramSchmidt_mem_prefix_orthogonal f j) hy
  have hboth : gramSchmidt ℝ f j - y ∈ P ⊓ Pᗮ := ⟨hdiff, horth⟩
  rw [P.inf_orthogonal_eq_bot] at hboth
  exact sub_eq_zero.mp hboth

/-- **Proposition 3.2, proof in Appendix A.4:** "The prefix is kept fixed throughout, so its Gram–Schmidt vectors are
preserved." -/
theorem gramSchmidt_eq_of_span_eq (f g : Fin n → E) (j : Fin n)
    (hspan : Submodule.span ℝ (f '' Set.Iio j) = Submodule.span ℝ (g '' Set.Iio j))
    (hsub : f j - g j ∈ Submodule.span ℝ (f '' Set.Iio j)) :
    gramSchmidt ℝ f j = gramSchmidt ℝ g j := by
  apply gramSchmidt_eq_of_residual f j (gramSchmidt ℝ g j)
  · have hg := gramSchmidt_sub_mem_prefixSpan g j
    rw [← hspan] at hg
    convert (Submodule.span ℝ (f '' Set.Iio j)).add_mem hsub hg using 1; abel
  · rw [hspan]
    exact gramSchmidt_mem_prefix_orthogonal g j
end CvprFasterSVP.GDD26.A4Math
namespace CvprFasterSVP.GDD26.A4Math
variable {m d : ℕ}
/-- **Proposition 3.2, proof in Appendix A.4:** "The prefix is kept fixed throughout, so its Gram–Schmidt vectors are
preserved." -/
theorem norm_toE (v : Fin m → ℚ) : ‖toE v‖ = norm v := by
  rw [EuclideanSpace.norm_eq]
  change Real.sqrt (∑ i, ‖(v i : ℝ)‖ ^ 2) = _
  simp only [norm, normSq, Real.norm_eq_abs, sq_abs, Rat.cast_sum, Rat.cast_pow]
/-- **Proposition 3.2, proof in Appendix A.4:** "The prefix is kept fixed throughout, so its Gram–Schmidt vectors are
preserved." -/
theorem toE_sub (u v : Fin m → ℚ) : toE (u-v) = toE u - toE v := by
  ext i
  simp [toE]
/-- **Proposition 3.2, proof in Appendix A.4:** "The prefix is kept fixed throughout, so its Gram–Schmidt vectors are
preserved." -/
theorem toE_smul (a : ℚ) (v : Fin m → ℚ) : toE (a • v) = (a : ℝ) • toE v := by
  ext i
  simp [toE]
/-- **Proposition 3.2, proof in Appendix A.4:** "The prefix is kept fixed throughout, so its Gram–Schmidt vectors are
preserved." -/
theorem inner_toE (u v : Fin m → ℚ) :
    inner ℝ (toE u) (toE v) = ((u ⬝ᵥ v : ℚ) : ℝ) := by
  simp [toE, EuclideanSpace.inner_toLp_toLp, dotProduct, mul_comm]
end CvprFasterSVP.GDD26.A4Math
namespace CvprFasterSVP.GDD26.A4Math
variable {m d : ℕ}
/-- **Proposition 3.2, proof in Appendix A.4:** "The prefix is kept fixed throughout, so its Gram–Schmidt vectors are
preserved." -/
theorem toE_mulVec (A : Matrix (Fin m) (Fin d) ℚ) (c : Fin d → ℚ) :
    toE (A.mulVec c) = ∑ a, (c a : ℝ) • toE (col A a) := by
  ext r
  simp [toE, Matrix.mulVec, dotProduct, col, mul_comm]
/-- **Proposition 3.2, proof in Appendix A.4:** "The prefix is kept fixed throughout, so its Gram–Schmidt vectors are
preserved." -/
theorem toE_mulVec_mem_span (A : Matrix (Fin m) (Fin d) ℚ) (c : Fin d → ℚ) :
    toE (A.mulVec c) ∈ Submodule.span ℝ (Set.range (fun a => toE (col A a))) := by
  rw [toE_mulVec]
  apply Submodule.sum_mem
  intro a _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
end CvprFasterSVP.GDD26.A4Math
namespace CvprFasterSVP.GDD26.A4Math
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
end CvprFasterSVP.GDD26.A4Math

namespace CvprFasterSVP.GDD26.A4Math

/-- **Proposition 3.2, proof in Appendix A.4:** "The prefix is kept fixed throughout, so its Gram–Schmidt vectors are
preserved." A rational projected vector is the selected Gram–Schmidt vector
when its residual lies in the prefix span and it is orthogonal to that span. -/
theorem gs_eq_of_orthogonal_residual {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℚ)
    (j : Fin d) (v : Fin m → ℚ)
    (hres : toE (col B j) - toE v ∈
      Submodule.span ℝ ((fun a => toE (col B a)) '' Set.Iio j))
    (horth : toE v ∈ (Submodule.span ℝ
      ((fun a => toE (col B a)) '' Set.Iio j))ᗮ) : gs B j = toE v :=
  gramSchmidt_eq_of_residual (fun a => toE (col B a)) j (toE v) hres horth

end CvprFasterSVP.GDD26.A4Math

namespace CvprFasterSVP.GDD26.A4Math
variable {m d i : ℕ}
/-- **Proposition 3.2, proof in Appendix A.4:** "Its orthogonal projection and remaining lattice are"
"π = I − F (F T F )−1 F T" and "The prefix is kept fixed throughout, so its Gram–Schmidt vectors are
preserved." -/
theorem projection_toE_orthogonal (F : Matrix (Fin m) (Fin i) ℚ) (hF : FullColRank F)
    (v : Fin m → ℚ) : toE ((A4.orthogonalProjection F).mulVec v) ∈
      (Submodule.span ℝ (Set.range (fun a => toE (col F a))))ᗮ := by
  let p := (A4.orthogonalProjection F).mulVec v
  have hFT : F.transpose.mulVec p = 0 := by
    dsimp [p]
    rw [Matrix.mulVec_mulVec, A4.transpose_prefix_mul_orthogonalProjection F hF,
      Matrix.zero_mulVec]
  apply (Submodule.mem_orthogonal' _ _).2
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨a, rfl⟩
    rw [inner_toE]
    change ((∑ r, p r * F r a : ℚ) : ℝ) = 0
    exact_mod_cast (show (∑ r, p r * F r a : ℚ) = 0 by
      simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hFT a)
  | zero => simp
  | add x y hx hy ihx ihy => simp [inner_add_right, ihx, ihy]
  | smul a x hx ih => simp [inner_smul_right, ih]

/-- **Proposition 3.2, proof in Appendix A.4:** "Its orthogonal projection and remaining lattice are"
"π = I − F (F T F )−1 F T" and "The prefix is kept fixed throughout, so its Gram–Schmidt vectors are
preserved." -/
theorem gs_eq_orthogonalProjection (B : Matrix (Fin m) (Fin d) ℚ)
    (j : Fin d) (F : Matrix (Fin m) (Fin i) ℚ) (hF : FullColRank F)
    (hspan : Submodule.span ℝ ((fun a => toE (col B a)) '' Set.Iio j) =
      Submodule.span ℝ (Set.range (fun a => toE (col F a)))) :
    gs B j = toE ((A4.orthogonalProjection F).mulVec (col B j)) := by
  apply gs_eq_of_orthogonal_residual B j _
  · rw [hspan, ← toE_sub, A4.orthogonalProjection_residual]
    exact toE_mulVec_mem_span _ _
  · rw [hspan]
    exact projection_toE_orthogonal F hF _
end CvprFasterSVP.GDD26.A4Math
namespace CvprFasterSVP.GDD26.A4Math
variable {m d : ℕ}
/-- The earlier columns of an arbitrary rectangular rational basis. -/
def prefixMatrix (B : Matrix (Fin m) (Fin d) ℚ) (j : Fin d) :
    Matrix (Fin m) (Fin j.val) ℚ := fun r a => B r ⟨a.val, lt_trans a.isLt j.isLt⟩
/-- **Proposition 3.2, proof in Appendix A.4:** "Its orthogonal projection and remaining lattice are"
"π = I − F (F T F )−1 F T" and "The prefix is kept fixed throughout, so its Gram–Schmidt vectors are
preserved." -/
theorem prefixMatrix_image (B : Matrix (Fin m) (Fin d) ℚ) (j : Fin d) :
    (fun a => toE (col B a)) '' Set.Iio j =
      Set.range (fun a => toE (col (prefixMatrix B j) a)) := by
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨⟨a.val, ha⟩, ?_⟩
    rfl
  · rintro ⟨a, rfl⟩
    refine ⟨⟨a.val, lt_trans a.isLt j.isLt⟩, a.isLt, ?_⟩
    rfl
/-- **Proposition 3.2, proof in Appendix A.4:** "Its orthogonal projection and remaining lattice are"
"π = I − F (F T F )−1 F T" and "The prefix is kept fixed throughout, so its Gram–Schmidt vectors are
preserved." -/
theorem gs_eq_projected_prefix (B : Matrix (Fin m) (Fin d) ℚ) (j : Fin d)
    (hF : FullColRank (prefixMatrix B j)) :
    gs B j = toE ((A4.orthogonalProjection (prefixMatrix B j)).mulVec (col B j)) := by
  exact gs_eq_orthogonalProjection B j (prefixMatrix B j) hF
    (congrArg (Submodule.span ℝ) (prefixMatrix_image B j))
/-- **Proposition 3.2, proof in Appendix A.4:** "Its orthogonal projection and remaining lattice are"
"π = I − F (F T F )−1 F T" and "The prefix is kept fixed throughout, so its Gram–Schmidt vectors are
preserved." -/
theorem gs_norm_eq_projected_prefix (B : Matrix (Fin m) (Fin d) ℚ) (j : Fin d)
    (hF : FullColRank (prefixMatrix B j)) :
    ‖gs B j‖ = norm ((A4.orthogonalProjection (prefixMatrix B j)).mulVec (col B j)) := by
  rw [gs_eq_projected_prefix B j hF, norm_toE]
end CvprFasterSVP.GDD26.A4Math
namespace CvprFasterSVP.GDD26.A4Math
variable {m d : ℕ}
/-- **Proposition 3.2, proof in Appendix A.4:** "Its orthogonal projection and remaining lattice are"
"π = I − F (F T F )−1 F T" and "The prefix is kept fixed throughout, so its Gram–Schmidt vectors are
preserved." -/
theorem prefixMatrix_fullColRank (B : Matrix (Fin m) (Fin d) ℚ)
    (hB : FullColRank B) (j : Fin d) : FullColRank (prefixMatrix B j) := by
  change LinearIndependent ℚ ((col B) ∘
    (fun a : Fin j.val => (⟨a.val, lt_trans a.isLt j.isLt⟩ : Fin d)))
  apply hB.comp
  intro a b hab
  exact Fin.ext (congrArg (fun x : Fin d => x.val) hab)
/-- **Proposition 3.2, proof in Appendix A.4:** "Its orthogonal projection and remaining lattice are"
"π = I − F (F T F )−1 F T" and "The prefix is kept fixed throughout, so its Gram–Schmidt vectors are
preserved." -/
theorem gs_norm_eq_projected_prefix_of_det_ne_zero {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℚ) (hB : B.det ≠ 0) (j : Fin n) :
    ‖gs B j‖ = norm ((A4.orthogonalProjection (prefixMatrix B j)).mulVec (col B j)) := by
  apply gs_norm_eq_projected_prefix
  exact prefixMatrix_fullColRank B (Matrix.linearIndependent_cols_of_det_ne_zero hB) j
end CvprFasterSVP.GDD26.A4Math
