import ExactCVP.ReleaseGPVChartCore

/-!
# Constructing the Euclidean basis from the chart

The images of the integer unit vectors generate the slice. When the
slice spans the prefix space and its real dimension is the number of
coordinates, the same ordered family is a real basis. Only the choice
of ambient Euclidean coordinates uses an orthonormal basis.
-/

noncomputable section

namespace CVPRelease.GPVChart

open CVP.RankGap

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K P : AddSubgroup E} {S : Submodule ℝ E} {d : ℕ}
    (a : Chart.Data K P S d)

/-- Column `i` of the integer chart, in the prefix subspace. -/
def column (i : Fin d) : S := direction a (Pi.single i 1)

/-- The original ordered prefix vectors in the ambient space. -/
def prefixVector (i : Fin d) : E := (a.directions (Pi.single i 1) : E)

/-- Additivity alone suffices for the integer coordinate expansion. -/
theorem direction_eq_sum (z : Fin d → ℤ) :
    direction a z = ∑ i, z i • column a i := by
  let f : (Fin d → ℤ) →+ S :=
    { toFun := direction a
      map_zero' := by
        apply Subtype.ext
        simp [direction]
      map_add' := by
        intro x y
        apply Subtype.ext
        simp [direction] }
  have he : ∑ i, z i • (Pi.single i 1 : Fin d → ℤ) = z := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using (Pi.basisFun ℤ (Fin d)).sum_repr z
  have h := congrArg f he.symm
  rw [map_sum] at h
  simp only [map_zsmul] at h
  exact h

theorem directions_eq_sum (z : Fin d → ℤ) :
    (a.directions z : E) = ∑ i, z i • prefixVector a i := by
  have h := congrArg S.subtype (direction_eq_sum a z)
  rw [map_sum] at h
  simp only [map_zsmul] at h
  exact h

/-- The ordered vectors and the entire slice have the same real span,
even when the slice does not span the proposed prefix space. -/
theorem span_prefixVector :
    Submodule.span ℝ (Set.range (prefixVector a)) =
      Submodule.span ℝ (slice K S : Set E) := by
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩
    exact (a.directions (Pi.single i 1)).property
  · intro x hx
    obtain ⟨z, hz⟩ := a.directions.surjective ⟨x, hx⟩
    have he : (a.directions z : E) = x := congrArg Subtype.val hz
    rw [← he, directions_eq_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℝ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

variable (hspan : Submodule.span ℝ (slice K S : Set E) = S)
    (hfin : Module.finrank ℝ S = d)

include hspan in
theorem span_column : Submodule.span ℝ (Set.range (column a)) = ⊤ := by
  exact (S.span_range_subtype_eq_top_iff (s := prefixVector a)
    (fun i => (column a i).property)).mpr ((span_prefixVector a).trans hspan)

/-- The real prefix basis uses exactly the chart order. -/
def prefixBasis : Module.Basis (Fin d) ℝ S :=
  basisOfTopLeSpanOfCardEqFinrank (column a) (span_column a hspan).ge
    ((Fintype.card_fin d).trans hfin.symm)

theorem prefixBasis_apply (i : Fin d) : prefixBasis a hspan hfin i = column a i := by
  rw [prefixBasis, coe_basisOfTopLeSpanOfCardEqFinrank]

/-- Choose orthonormal coordinates on `S`, also in dimension zero. -/
def isometry : S ≃ₗᵢ[ℝ] GDD.Lattice.E d :=
  ((stdOrthonormalBasis ℝ S).reindex (finCongr hfin)).repr

/-- Express a Euclidean real basis as the nonsingular column matrix expected by GDD. -/
def ofRealBasis (b : Module.Basis (Fin d) ℝ (GDD.Lattice.E d)) : GDD.Lattice.Basis d where
  mat := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.toMatrix b
  det_ne_zero := ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.isUnit_det b).ne_zero

theorem ofRealBasis_apply (b : Module.Basis (Fin d) ℝ (GDD.Lattice.E d)) (i : Fin d) :
    (ofRealBasis b).realBasis i = b i := by
  rw [GDD.Lattice.Basis.realBasis_apply]
  ext j
  simp [ofRealBasis, Matrix.toLpLin_apply, Module.Basis.toMatrix_apply]

variable (I : S ≃ₗᵢ[ℝ] GDD.Lattice.E d)

/-- Build the GDD matrix in any given isometric frame for the prefix. -/
def basis : GDD.Lattice.Basis d :=
  ofRealBasis ((prefixBasis a hspan
    (I.toLinearEquiv.finrank_eq.trans finrank_euclideanSpace_fin)).map I.toLinearEquiv)

theorem basis_apply (i : Fin d) : (basis a hspan I).realBasis i = I (column a i) := by
  rw [basis, ofRealBasis_apply, Module.Basis.map_apply, prefixBasis_apply]
  rfl

/-- The matrix acts on every integer tuple exactly as the chart does. -/
theorem basis_compatible : Compatible a I (basis a hspan I) := by
  intro z
  rw [direction_eq_sum, map_sum, GDD.Lattice.Basis.point_eq_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, basis_apply]

/-- The hypotheses on the slice produce both pieces of Euclidean geometry. -/
theorem exists_compatible (hspan : Submodule.span ℝ (slice K S : Set E) = S)
    (hfin : Module.finrank ℝ S = d) :
    ∃ (J : S ≃ₗᵢ[ℝ] GDD.Lattice.E d) (C : GDD.Lattice.Basis d), Compatible a J C :=
  ⟨isometry hfin, basis a hspan (isometry hfin), basis_compatible a hspan (isometry hfin)⟩

end CVPRelease.GPVChart
