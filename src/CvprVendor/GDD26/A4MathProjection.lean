module

public import CvprVendor.GDD26.Problem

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

namespace CvprFasterSVP.GDD26.A4

variable {m i d : ℕ}

/-- The rational matrix of projection onto the orthogonal complement of the prefix. -/
def orthogonalProjection (F : Matrix (Fin m) (Fin i) ℚ) :
    Matrix (Fin m) (Fin m) ℚ :=
  1 - F * (F.transpose * F)⁻¹ * F.transpose

/-- The rational basis of the projected suffix lattice. -/
def projectedBasis (F : Matrix (Fin m) (Fin i) ℚ)
    (D : Matrix (Fin m) (Fin d) ℚ) : Matrix (Fin m) (Fin d) ℚ :=
  orthogonalProjection F * D

/-- First `i` columns of a square basis of dimension `i + d`. -/
def prefixBlock (B : Matrix (Fin (i + d)) (Fin (i + d)) ℚ) :
    Matrix (Fin (i + d)) (Fin i) ℚ := fun r c => B r (c.castAdd d)

/-- Last `d` columns of a square basis of dimension `i + d`. -/
def suffix (B : Matrix (Fin (i + d)) (Fin (i + d)) ℚ) :
    Matrix (Fin (i + d)) (Fin d) ℚ := fun r c => B r (c.natAdd i)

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

/-- **Proposition 3.2, proof in Appendix A.4:** "Suppose a prefix F = (b1 , . . . , bi ) has been fixed as part of a
basis (F, D) of Γ." A prefix of a nonsingular basis has independent columns. -/
theorem fullColRank_prefixBlock
    (B : Matrix (Fin (i + d)) (Fin (i + d)) ℚ) (hB : B.det ≠ 0) :
    FullColRank (prefixBlock B : Matrix (Fin (i + d)) (Fin i) ℚ) := by
  exact (Matrix.linearIndependent_cols_of_det_ne_zero hB).comp
    (Fin.castAdd d) (Fin.castAdd_injective i d)

/-- **Proposition 3.2, proof in Appendix A.4:** "an output with coefficient vector
z lifts to Dz." Split a vector's coordinates along the fixed prefix and suffix. -/
theorem mulVec_split (B : Matrix (Fin (i + d)) (Fin (i + d)) ℚ)
    (z : Fin (i + d) → ℚ) : B.mulVec z =
      (prefixBlock B).mulVec (fun j => z (j.castAdd d)) +
      (suffix B).mulVec (fun j => z (j.natAdd i)) := by
  funext r
  exact Fin.sum_univ_add (fun j => B r j * z j)

/-- **Proposition 3.2, proof in Appendix A.4:** "Λ = (πD)Zd = πΓ".
Projection of a complete coefficient vector depends only on its suffix. -/
theorem orthogonalProjection_basis_mulVec
    (B : Matrix (Fin (i + d)) (Fin (i + d)) ℚ) (hB : B.det ≠ 0)
    (z : Fin (i + d) → ℚ) :
    (orthogonalProjection (prefixBlock B : Matrix (Fin (i + d)) (Fin i) ℚ)).mulVec
      (B.mulVec z) =
      (projectedBasis (prefixBlock B) (suffix B)).mulVec
        (fun j => z (j.natAdd i)) := by
  rw [mulVec_split B z, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    orthogonalProjection_mul_prefix _ (fullColRank_prefixBlock B hB),
    Matrix.zero_mulVec, zero_add]
  exact Matrix.mulVec_mulVec _ _ _

/-- **Proposition 3.2, proof in Appendix A.4:** "Λ = (πD)Zd = πΓ". -/
theorem lattice_projected_suffix
    (B : Matrix (Fin (i + d)) (Fin (i + d)) ℚ) (hB : B.det ≠ 0) :
    lattice (projectedBasis (prefixBlock B : Matrix (Fin (i + d)) (Fin i) ℚ) (suffix B)) =
      (orthogonalProjection (prefixBlock B)).mulVec '' lattice B := by
  ext v
  constructor
  · rintro ⟨z, rfl⟩
    let z' : Fin (i + d) → ℤ := Fin.addCases (fun _ => 0) z
    refine ⟨B.mulVec (fun j => (z' j : ℚ)), ⟨z', rfl⟩, ?_⟩
    rw [orthogonalProjection_basis_mulVec B hB]
    simp [z', Fin.addCases_right]
  · rintro ⟨w, ⟨z, rfl⟩, rfl⟩
    rw [orthogonalProjection_basis_mulVec B hB]
    exact ⟨(fun j => z (j.natAdd i)), rfl⟩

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

/-- **Proposition 3.2, proof in Appendix A.4:** "Replacing the remaining basis by
this completion fixes the selected vector while preserving a basis of Γ, so the next projected lattice
is discrete." The projected suffix still has independent columns. -/
theorem fullColRank_projected_suffix
    (B : Matrix (Fin (i + d)) (Fin (i + d)) ℚ) (hB : B.det ≠ 0) :
    FullColRank (projectedBasis (prefixBlock B : Matrix (Fin (i + d)) (Fin i) ℚ)
      (suffix B)) := by
  apply Matrix.mulVec_injective_iff.mp
  intro x y hxy
  let z := x - y
  have hz : (projectedBasis (prefixBlock B : Matrix (Fin (i + d)) (Fin i) ℚ)
      (suffix B)).mulVec z = 0 := by
    dsimp [z]
    rw [Matrix.mulVec_sub]
    exact sub_eq_zero.mpr hxy
  change (orthogonalProjection (prefixBlock B) * suffix B).mulVec z = 0 at hz
  rw [← Matrix.mulVec_mulVec] at hz
  obtain ⟨a, ha⟩ := (orthogonalProjection_mulVec_eq_zero_iff _
    (fullColRank_prefixBlock B hB) _).mp hz
  let z' : Fin (i + d) → ℚ := Fin.addCases (-a) z
  have hz' : B.mulVec z' = 0 := by
    rw [mulVec_split]
    simp only [z', Fin.addCases_left, Fin.addCases_right]
    rw [ha, Matrix.mulVec_neg, neg_add_cancel]
  have hzero : z' = 0 := Matrix.mulVec_injective_of_det_ne_zero hB
    (by simpa only [Matrix.mulVec_zero] using hz')
  have hzs : z = 0 := by
    funext j
    have h := congrFun hzero (j.natAdd i)
    simpa [z', Fin.addCases_right] using h
  exact sub_eq_zero.mp hzs

/-- **Proposition 3.2, proof in Appendix A.4:** "Choose d independent projections."
A rational lattice basis supplies a finite radius for its full successive minimum. -/
theorem successiveRadii_nonempty (A : Matrix (Fin m) (Fin d) ℚ)
    (hA : FullColRank A) :
    {r : ℝ | ∃ v : Fin d → Fin m → ℚ, (∀ j, v j ∈ lattice A) ∧
      LinearIndependent ℚ v ∧ ∀ j, norm (v j) ≤ r}.Nonempty := by
  classical
  refine ⟨∑ j, norm (col A j), col A, ?_, hA, ?_⟩
  · intro j
    refine ⟨Pi.single j 1, ?_⟩
    have hcast : (fun t : Fin d => ((Pi.single j (1 : ℤ) : Fin d → ℤ) t : ℚ)) =
        (Pi.single j (1 : ℚ) : Fin d → ℚ) := by
      funext t
      simp [Pi.single_apply]
    change A.mulVec (fun t => ((Pi.single j (1 : ℤ) : Fin d → ℤ) t : ℚ)) = _
    rw [hcast]
    exact Matrix.mulVec_single_one _ _
  · intro j
    exact Finset.single_le_sum (f := fun t => norm (col A t))
      (fun t _ => Real.sqrt_nonneg _) (Finset.mem_univ j)

/-- **Proposition 3.2, proof in Appendix A.4:** "Choose d independent projections."
Any spanning family of a space containing `d` independent vectors has a
subfamily of `d` independent vectors. -/
theorem exists_independent_subfamily {n : ℕ} (v : Fin n → Fin m → ℚ)
    (w : Fin d → Fin m → ℚ) (hw : LinearIndependent ℚ w)
    (hspan : Submodule.span ℚ (Set.range w) ≤ Submodule.span ℚ (Set.range v)) :
    ∃ f : Fin d → Fin n, LinearIndependent ℚ (v ∘ f) := by
  classical
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℚ v
  let : Finite κ := Finite.of_injective a ha
  let : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card (Fin d) ≤ Fintype.card κ := by
    rw [← finrank_span_eq_card hw, ← finrank_span_eq_card hli, hsp]
    exact Submodule.finrank_mono hspan
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact ⟨a ∘ e, by simpa only [Function.comp_assoc] using hli.comp e e.injective⟩

/-- **Proposition 3.2, proof in Appendix A.4:** "The projections of n independent vectors of length at most λn (Γ) span the remaining space.
Choose d independent projections." The image-lattice hypothesis allows the
same statement for any supplied full-rank rational prefix and suffix split. -/
theorem succMin_projectedBasis_le_lambdaN {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℚ) (F : Matrix (Fin n) (Fin i) ℚ)
    (D : Matrix (Fin n) (Fin d) ℚ) (hn : 0 < n) (hd : 0 < d)
    (hB : B.det ≠ 0) (hF : FullColRank F) (hD : FullColRank (projectedBasis F D))
    (himage : lattice (projectedBasis F D) = (orthogonalProjection F).mulVec '' lattice B) :
    succMin (projectedBasis F D) d ≤ lambdaN B := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  apply le_csInf (successiveRadii_nonempty B (Matrix.linearIndependent_cols_of_det_ne_zero hB))
  rintro r ⟨v, hmem, hli, hnorm⟩
  let P := orthogonalProjection F
  have hvspan : Submodule.span ℚ (Set.range v) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by simp)
  have hpvspan : Submodule.span ℚ (Set.range (P.mulVec ∘ v)) =
      LinearMap.range P.mulVecLin := by
    rw [Set.range_comp]
    change Submodule.span ℚ ((P.mulVecLin : _ → _) '' Set.range v) = _
    rw [← Submodule.map_span, hvspan, ← LinearMap.range_eq_map]
  have hspan : Submodule.span ℚ (Set.range (col (projectedBasis F D))) ≤
      Submodule.span ℚ (Set.range (P.mulVec ∘ v)) := by
    rw [hpvspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact ⟨col D j, rfl⟩
  obtain ⟨f, hf⟩ := exists_independent_subfamily (P.mulVec ∘ v)
    (col (projectedBasis F D)) hD hspan
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro s ⟨w, _, _, hw⟩
    exact (Real.sqrt_nonneg _).trans (hw ⟨0, hd⟩)
  · refine ⟨(P.mulVec ∘ v) ∘ f, ?_, hf, ?_⟩
    · intro j
      rw [himage]
      exact ⟨v (f j), hmem (f j), rfl⟩
    · intro j
      exact (norm_orthogonalProjection_le F hF (v (f j))).trans (hnorm (f j))

end CvprFasterSVP.GDD26.A4
