/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Lattice.PrefixDeterminant
public import CVPBase.Lattice.EuclideanProjection
public import CVPBase.Lattice.Covolume
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Data.Rat.BigOperators

/-!
# Euclidean interpretation of rational Gram–Schmidt

The embedded output agrees with Mathlib's unnormalized orthogonalization.
The comparison includes zero residuals. For a basis, multiplying the real
lengths gives the intrinsic covolume in the real span.

Adapted from Yiming Gao, `LinftySVP/Preprocessing/RationalGS.lean`,
Apache-2.0. See `NOTICE.md`.
-/

public section

namespace CVPBase
open InnerProductSpace
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] {n : ℕ} (A : Matrix ι (Fin n) ℚ)

/-- The rational component maps to orthogonal projection onto a real line. -/
theorem euclideanEmbedding_dotComponent (u x : ι → ℚ) :
    euclideanEmbedding (dotComponent u x) =
      (ℝ ∙ euclideanEmbedding u).starProjection (euclideanEmbedding x) := by
  rw [dotComponent, map_rat_smul, ← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_div,
    ← inner_euclideanEmbedding, ← inner_euclideanEmbedding, real_inner_self_eq_norm_sq,
    Submodule.starProjection_singleton]
  rfl

/-- Orthogonalizing over the rationals and then embedding gives Mathlib's Gram–Schmidt family. -/
theorem euclideanEmbedding_rationalGS (j : Fin n) :
    euclideanEmbedding (rationalGS A j) =
      gramSchmidt ℝ (euclideanEmbedding ∘ A.col) j := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [rationalGS_eq_sub_sum, map_sub, map_sum, gramSchmidt_def]
    apply congrArg (euclideanEmbedding (A.col j) - ·)
    refine Finset.sum_congr rfl fun i hi => ?_
    change euclideanEmbedding (dotComponent (rationalGS A i) (A.col j)) = _
    rw [euclideanEmbedding_dotComponent, ih i (Finset.mem_Iio.mp hi)]
    rfl

/-- The exact squared length is the squared norm of the corresponding real vector. -/
theorem gsLengthSq_eq_norm_sq (j : Fin n) :
    (gsLengthSq A j : ℝ) = ‖gramSchmidt ℝ (euclideanEmbedding ∘ A.col) j‖ ^ 2 := by
  rw [gsLengthSq, ← inner_euclideanEmbedding, real_inner_self_eq_norm_sq,
    euclideanEmbedding_rationalGS]

/-- The Gram–Schmidt coefficient maps to the real inner-product formula. -/
theorem gsCoeff_eq_inner_div (i j : Fin n) :
    (gsCoeff A i j : ℝ) =
      ⟪gramSchmidt ℝ (euclideanEmbedding ∘ A.col) i, euclideanEmbedding (A.col j)⟫ /
        ‖gramSchmidt ℝ (euclideanEmbedding ∘ A.col) i‖ ^ 2 := by
  rw [gsCoeff, gsCoordinate, Rat.cast_div, ← inner_euclideanEmbedding,
    euclideanEmbedding_rationalGS, gsLengthSq_eq_norm_sq]

/-- The product of the Euclidean lengths of the orthogonalized basis is the covolume.
The input basis may have fewer columns than ambient coordinates. -/
theorem covolume_eq_prod_gramSchmidt_norm (h : LinearIndependent ℚ A.col) :
    covolume (columnLattice A) = ∏ j, ‖gramSchmidt ℝ (euclideanEmbedding ∘ A.col) j‖ := by
  rw [covolume, covolumeSq_eq_prod_gsLengthSq A h, Rat.cast_prod,
    Real.sqrt_prod _ (fun j _ => Rat.cast_nonneg.mpr (gsLengthSq_nonneg A j))]
  exact Finset.prod_congr rfl fun j _ => by rw [gsLengthSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

end CVPBase
