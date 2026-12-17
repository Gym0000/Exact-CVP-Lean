import ExactCVP.ReleaseChartBasis
import ExactCVP.ReleaseGPVChart
import ExactCVP.ReleaseIsometry
import ExactCVP.ReleaseGridMatrix
import CVP.SmallRankGS
import CVPBase.Lattice.EuclideanGS
import ExactCVP.ReleaseRationalChartGS

/-!
# Ambient interpretation of the rational chart parameters

The geometric input is an ordered family of prefix columns and the actual
lift at the suffix under consideration. The target may have a component
outside the entire column span. No coordinates in a real isometry are used.
-/

noncomputable section
namespace CVPRelease.RationalChart

open CVP.FixedMoves (Ambient)
open CVP.FlagBasis CVP.RankGap CVPBase InnerProductSpace
open scoped InnerProductSpace Matrix

variable {m n d : ℕ}

section Columns

variable (C : Matrix (Fin m) (Fin n) ℚ)

/-- Real linear evaluation in the same row space as the rational input. -/
def columnMap : (Fin n → ℝ) →ₗ[ℝ] Ambient m :=
  (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap.comp
    (C.map (Rat.castHom ℝ)).mulVecLin

theorem columnMap_column (j : Fin n) :
    column (columnMap C) j = euclideanEmbedding (C.col j) := by
  rw [column, columnMap, LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  rfl

theorem columnMap_injective (hC : LinearIndependent ℚ C.col) :
    Function.Injective (columnMap C) :=
  (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.injective.comp
    (Matrix.mulVec_injective_iff.mpr (Isometry.real_matrix_independent C hC))

theorem evalInt_point (x : Fin n → ℤ) :
    Shear.evalInt (columnMap C) x = CVP.FixedMoves.point C x := by
  change columnMap C (fun i => (x i : ℝ)) = _
  rw [Shear.expand, Isometry.point_eq_sum_columns]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Int.cast_smul_eq_zsmul, columnMap_column]
  rfl

theorem evalInt_eq (x : Fin n → ℤ) :
    Shear.evalInt (columnMap C) x = euclideanEmbedding (Exact.point C x) := by
  rw [evalInt_point, Exact.point_eq]
  rfl

theorem latticeGroup_eq :
    Shear.latticeGroup (columnMap C) = CVP.ListCard.groupOf C := by
  ext y
  change (∃ x, Shear.evalInt (columnMap C) x = y) ↔ ∃ x, CVP.FixedMoves.point C x = y
  simp only [evalInt_point]

/-- Integer changes of basis commute with scalar extension on the entire real map. -/
theorem columnMap_change (D : Matrix (Fin n) (Fin n) ℤ) :
    columnMap (Exact.change C D) = transform (columnMap C) D := by
  have hc (j : Fin n) :
      column (columnMap (Exact.change C D)) j = column (transform (columnMap C) D) j := by
    rw [← ChartBasis.evalInt_single, ← ChartBasis.evalInt_single, evalInt_point,
      Exact.change_eq, Isometry.queryMatrix_point, ← evalInt_point]
    exact (transform_int (columnMap C) D (Pi.single j 1)).symm
  apply LinearMap.ext
  intro v
  rw [Shear.expand, Shear.expand (transform _ _)]
  exact Finset.sum_congr rfl fun i _ => by rw [hc]

end Columns

section Projection

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K P : AddSubgroup E} {S : Submodule ℝ E} (a : Chart.Data K P S d)

/-- Gram–Schmidt uses only vectors already in the chart's direction subspace. -/
theorem prefixGS_mem (i : Fin d) : gramSchmidt ℝ (GPVChart.prefixVector a) i ∈ S := by
  have h : Submodule.span ℝ (Set.range (gramSchmidt ℝ (GPVChart.prefixVector a))) ≤ S := by
    rw [span_gramSchmidt]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact (GPVChart.column a j).property
  exact h (Submodule.subset_span (Set.mem_range_self i))

/-- Self-adjointness transfers the projection to the fixed Gram–Schmidt vector.
The representative and target themselves need not belong to the prefix. -/
theorem prefixCenter_unprojected (t : E) (p : P) (i : Fin d) (z : Fin d → ℤ) :
    GPVChart.prefixCenter a t p i z =
      -⟪gramSchmidt ℝ (GPVChart.prefixVector a) i,
        (a.representative p : E) - t +
          ∑ j ∈ Finset.Ioi i, z j • GPVChart.prefixVector a j⟫_ℝ /
        ‖gramSchmidt ℝ (GPVChart.prefixVector a) i‖ ^ 2 := by
  dsimp only [GPVChart.prefixCenter]
  rw [inner_add_right, ← S.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (prefixGS_mem a i), ← inner_add_right]

end Projection

section Parameters

variable (C : Matrix (Fin m) (Fin n) ℚ) (hd : d ≤ n)
    {K P : AddSubgroup (Ambient m)} {S : Submodule ℝ (Ambient m)}
    (a : Chart.Data K P S d)
    (hv : ∀ i, GPVChart.prefixVector a i = column (columnMap C) (i.castLE hd))

include hv

/-- The actual prefix vector after orthogonalization, with the original index. -/
theorem prefixGS_eq (i : Fin d) :
    gramSchmidt ℝ (GPVChart.prefixVector a) i =
      euclideanEmbedding (rationalGS C (i.castLE hd)) := by
  have he : GPVChart.prefixVector a = (euclideanEmbedding ∘ C.col) ∘ Fin.castLE hd :=
    funext fun j => (hv j).trans (columnMap_column C _)
  rw [he, GPVChart.gramSchmidt_prefix, euclideanEmbedding_rationalGS]

theorem prefixGS_norm_sq (i : Fin d) :
    ‖gramSchmidt ℝ (GPVChart.prefixVector a) i‖ ^ 2 = (gsLengthSq C (i.castLE hd) : ℝ) := by
  rw [prefixGS_eq C hd a hv, euclideanEmbedding_rationalGS, gsLengthSq_eq_norm_sq]

/-- Only the representative at this point is needed. In particular, no
inverse from real projected points to rational coordinates is an input. -/
theorem prefixCenter_eq (target u : Fin m → ℚ) (p : P)
    (hu : (a.representative p : Ambient m) = euclideanEmbedding u)
    (i : Fin d) (z : Fin d → ℤ) :
    GPVChart.prefixCenter a (euclideanEmbedding target) p i z =
      (center C hd target u i z : ℝ) := by
  rw [prefixCenter_unprojected, prefixGS_norm_sq C hd a hv, prefixGS_eq C hd a hv, hu,
    center_eq, Rat.cast_div, Rat.cast_neg, ← inner_euclideanEmbedding,
    map_add, map_sub, map_sum]
  simp only [map_zsmul, hv, columnMap_column]

/-- The cast identity holds even for zero denominators under totalized division. -/
theorem prefixWidth_sq {s : ℝ} {Q : ℚ} (hs : s ^ 2 = (Q : ℝ)) (i : Fin d) :
    GPVChart.prefixWidth a s i ^ 2 = (widthSq C hd Q i : ℝ) := by
  rw [GPVChart.prefixWidth, div_pow, hs, prefixGS_norm_sq C hd a hv,
    widthSq_eq, Rat.cast_div]

theorem prefixWidth_eq_sqrt {s : ℝ} {Q : ℚ} (hs : s ^ 2 = (Q : ℝ)) (hs₀ : 0 ≤ s)
    (i : Fin d) : GPVChart.prefixWidth a s i = Real.sqrt (widthSq C hd Q i : ℝ) := by
  rw [← prefixWidth_sq C hd a hv hs, GPVChart.prefixWidth,
    Real.sqrt_sq (div_nonneg hs₀ (norm_nonneg _))]

omit hv in
/-- In the flag of the given columns the span premise of `chartLaw` is automatic. -/
theorem span_slice (b : Chart.Data K P (flag (columnMap C) d) d)
    (hb : ∀ i, GPVChart.prefixVector b i = column (columnMap C) (i.castLE hd)) :
    Submodule.span ℝ (slice K (flag (columnMap C) d) : Set (Ambient m)) =
      flag (columnMap C) d := by
  rw [← GPVChart.span_prefixVector b]
  refine congrArg (Submodule.span ℝ) (show Set.range (GPVChart.prefixVector b) =
    column (columnMap C) '' {i | i.val < d} from ?_)
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.castLE hd, i.isLt, (hb i).symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i.val, hi⟩, hb _⟩

end Parameters

-- The real column map belongs to the geometric specification.
#print axioms columnMap
#print axioms columnMap_column
#print axioms columnMap_injective
#print axioms evalInt_point
#print axioms evalInt_eq
#print axioms latticeGroup_eq
#print axioms columnMap_change
#print axioms prefixGS_mem
#print axioms prefixCenter_unprojected
#print axioms prefixGS_eq
#print axioms prefixGS_norm_sq
#print axioms prefixCenter_eq
#print axioms prefixWidth_sq
#print axioms prefixWidth_eq_sqrt
#print axioms span_slice

end CVPRelease.RationalChart
