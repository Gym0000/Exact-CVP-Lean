module

public import FastersvpLean.GDD26.Problem

@[expose] public section


/-!
# Rational orthogonal projections in GDD26, Appendix A.4

## Modelling notes

The projector is the paper's explicit rational matrix
`I - F (Fᵀ F)⁻¹ Fᵀ`. Its input is an arbitrary full-column-rank prefix `F`;
`projectedBasis F D` represents the remaining lattice in the original ambient
coordinates, so `latDet` is the intrinsic Gram covolume from `Problem`.
For a square basis the split is indexed by `n = i + d`, avoiding changes of
finite index types between `d` and `n - i`. All lengths and minima use the
project's rational matrix API. Integer coefficient determinants account for
the covolume comparison with sublattices.
-/

noncomputable section

namespace FasterSVP.GDD26.A4

variable {m i d : ℕ}

/-- The rational matrix of projection onto the orthogonal complement of the prefix. -/
def orthogonalProjection (F : Matrix (Fin m) (Fin i) ℚ) :
    Matrix (Fin m) (Fin m) ℚ :=
  1 - F * (F.transpose * F)⁻¹ * F.transpose

/-- The rational basis of the projected suffix lattice. -/
def projectedBasis (F : Matrix (Fin m) (Fin i) ℚ)
    (D : Matrix (Fin m) (Fin d) ℚ) : Matrix (Fin m) (Fin d) ℚ :=
  orthogonalProjection F * D

/-- **Proposition 3.2, proof in Appendix A.4:** "Suppose a prefix F = (b1 , . . . , bi ) has been fixed as part of a
basis (F, D) of Γ." The prefix Gram matrix is nonsingular. -/
theorem gram_isUnit (F : Matrix (Fin m) (Fin i) ℚ) (hF : FullColRank F) :
    IsUnit (F.transpose * F).det := by
  have hker : LinearMap.ker (F.transpose * F).mulVecLin = ⊥ := by
    rw [Matrix.ker_mulVecLin_transpose_mul_self, LinearMap.ker_eq_bot]
    exact Matrix.mulVec_injective_iff.mpr hF
  exact (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit.mp (LinearMap.ker_eq_bot.mp hker))

/-- **Proposition 3.2, proof in Appendix A.4:** "π = I − F (F T F )−1 F T".
The projection kills the fixed prefix. -/
theorem orthogonalProjection_mul_prefix (F : Matrix (Fin m) (Fin i) ℚ)
    (hF : FullColRank F) : orthogonalProjection F * F = 0 := by
  unfold orthogonalProjection
  rw [Matrix.sub_mul, Matrix.one_mul]
  have h := Matrix.nonsing_inv_mul (F.transpose * F) (gram_isUnit F hF)
  calc
    F - F * (F.transpose * F)⁻¹ * F.transpose * F =
        F - F * ((F.transpose * F)⁻¹ * (F.transpose * F)) := by
      simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h, Matrix.mul_one, sub_self]

/-- **Proposition 3.2, proof in Appendix A.4:** "Its orthogonal projection and remaining lattice are".
Every projected vector is orthogonal to the prefix. -/
theorem transpose_prefix_mul_orthogonalProjection (F : Matrix (Fin m) (Fin i) ℚ)
    (hF : FullColRank F) : F.transpose * orthogonalProjection F = 0 := by
  unfold orthogonalProjection
  rw [Matrix.mul_sub, Matrix.mul_one]
  have h := Matrix.mul_nonsing_inv (F.transpose * F) (gram_isUnit F hF)
  calc
    F.transpose - F.transpose * (F * (F.transpose * F)⁻¹ * F.transpose) =
        F.transpose - ((F.transpose * F) * (F.transpose * F)⁻¹) * F.transpose := by
      simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h, Matrix.one_mul, sub_self]

/-- **Proposition 3.2, proof in Appendix A.4:** "Its orthogonal projection and remaining lattice are".
Applying the projection twice has the same effect as applying it once. -/
theorem orthogonalProjection_idempotent (F : Matrix (Fin m) (Fin i) ℚ)
    (hF : FullColRank F) : orthogonalProjection F * orthogonalProjection F =
      orthogonalProjection F := by
  unfold orthogonalProjection at *
  rw [Matrix.mul_sub, Matrix.mul_one]
  have hzero := orthogonalProjection_mul_prefix F hF
  change (1 - F * (F.transpose * F)⁻¹ * F.transpose) * F = 0 at hzero
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hzero, Matrix.zero_mul,
    Matrix.zero_mul, sub_zero]

/-- **Proposition 3.2, proof in Appendix A.4:** "π = I − F (F T F )−1 F T".
The component removed by projection is an explicit rational prefix combination. -/
theorem orthogonalProjection_residual (F : Matrix (Fin m) (Fin i) ℚ)
    (v : Fin m → ℚ) : v - (orthogonalProjection F).mulVec v =
      F.mulVec ((F.transpose * F)⁻¹.mulVec (F.transpose.mulVec v)) := by
  simp [orthogonalProjection, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]

/-- **Proposition 3.2, proof in Appendix A.4:** "The projections of n independent vectors of length at most λn (Γ) span the remaining space."
Projection does not increase squared Euclidean length. -/
theorem normSq_orthogonalProjection_le (F : Matrix (Fin m) (Fin i) ℚ)
    (hF : FullColRank F) (v : Fin m → ℚ) :
    normSq ((orthogonalProjection F).mulVec v) ≤ normSq v := by
  let p := (orthogonalProjection F).mulVec v
  have hp : F.transpose.mulVec p = 0 := by
    dsimp [p]
    rw [Matrix.mulVec_mulVec, transpose_prefix_mul_orthogonalProjection F hF,
      Matrix.zero_mulVec]
  have hw : v - p = F.mulVec ((F.transpose * F)⁻¹.mulVec (F.transpose.mulVec v)) := by
    dsimp [p, orthogonalProjection]
    simp [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
  have hcross : dotProduct p (v - p) = 0 := by
    have hpt : Matrix.vecMul p F = F.transpose.mulVec p := by
      simpa only [Matrix.transpose_transpose] using Matrix.vecMul_transpose F.transpose p
    rw [hw, Matrix.dotProduct_mulVec, hpt, hp, zero_dotProduct]
  have hidentity : normSq v = normSq p + normSq (v - p) +
      2 * dotProduct p (v - p) := by
    simp only [normSq, Pi.sub_apply, dotProduct]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hnonneg : 0 ≤ normSq (v - p) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [hcross, mul_zero, add_zero] at hidentity
  linarith

/-- **Proposition 3.2, proof in Appendix A.4:** "The projections of n independent vectors of length at most λn (Γ) span the remaining space."
Projection does not increase Euclidean length. -/
theorem norm_orthogonalProjection_le (F : Matrix (Fin m) (Fin i) ℚ)
    (hF : FullColRank F) (v : Fin m → ℚ) :
    norm ((orthogonalProjection F).mulVec v) ≤ norm v := by
  apply Real.sqrt_le_sqrt
  exact_mod_cast normSq_orthogonalProjection_le F hF v

/-- **Proposition 3.2, proof in Appendix A.4:** "Its orthogonal projection and remaining lattice are".
The kernel of projection is exactly the rational span of the prefix. -/
theorem orthogonalProjection_mulVec_eq_zero_iff
    (F : Matrix (Fin m) (Fin i) ℚ) (hF : FullColRank F) (v : Fin m → ℚ) :
    (orthogonalProjection F).mulVec v = 0 ↔ ∃ a : Fin i → ℚ, v = F.mulVec a := by
  constructor
  · intro hv
    refine ⟨(F.transpose * F)⁻¹.mulVec (F.transpose.mulVec v), ?_⟩
    simp only [orthogonalProjection, Matrix.sub_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec] at hv
    exact sub_eq_zero.mp hv
  · rintro ⟨a, rfl⟩
    rw [Matrix.mulVec_mulVec, orthogonalProjection_mul_prefix F hF, Matrix.zero_mulVec]

end FasterSVP.GDD26.A4
