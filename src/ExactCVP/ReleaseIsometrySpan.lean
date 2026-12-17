import GDD.Lattice.Basic
import GDD.External.SD16.KernelRational
import CVP.ListCard
import Mathlib

/-!
# Euclidean coordinates for a rectangular rational lattice

The real span is taken in the same ambient space as `CVP.FixedMoves.point`.
A rational left inverse witnesses independence even after extending scalars.
Only the real column span is given orthonormal coordinates.
-/

noncomputable section

namespace CVPRelease.Isometry

open GDD.Lattice
open CVP.FixedMoves
open scoped Matrix

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)

/-- The columns in the Euclidean space of the original rows. -/
def column (j : Fin n) : Ambient m :=
  WithLp.toLp 2 fun i => (A i j : ℝ)

/-- The real column span with its inherited Euclidean norm. -/
def columnSpan : Submodule ℝ (Ambient m) :=
  Submodule.span ℝ (Set.range (column A))

/-- Entrywise scalar extension preserves independence for rectangular inputs. -/
theorem real_matrix_independent (hA : LinearIndependent ℚ A.col) :
    LinearIndependent ℝ (A.map (Rat.castHom ℝ)).col := by
  obtain ⟨L, hL⟩ := Matrix.vecMul_surjective_iff_exists_left_inverse.mp hA.vecMul_surjective
  have h : L.map (Rat.castHom ℝ) * A.map (Rat.castHom ℝ) = 1 := by
    rw [← Matrix.map_mul, hL]
    exact map_one (Rat.castHom ℝ).mapMatrix
  apply Matrix.mulVec_injective_iff.mp
  intro x y he
  have he' := congrArg (L.map (Rat.castHom ℝ)).mulVec he
  simpa only [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] using he'

theorem column_independent (hA : LinearIndependent ℚ A.col) :
    LinearIndependent ℝ (column A) := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm
  exact (real_matrix_independent A hA).map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)

theorem finrank_columnSpan (hA : LinearIndependent ℚ A.col) :
    Module.finrank ℝ (columnSpan A) = n :=
  (finrank_span_eq_card (column_independent A hA)).trans (Fintype.card_fin n)

variable (hA : LinearIndependent ℚ A.col)

/-- Original ordered columns as a basis of their span. -/
def spanBasis : Module.Basis (Fin n) ℝ (columnSpan A) :=
  Module.Basis.span (column_independent A hA)

@[simp] theorem coe_spanBasis (j : Fin n) :
    (spanBasis A hA j : Ambient m) = column A j :=
  Module.Basis.coe_span_apply _ j

/-- An onto isometry in every rank, including zero. -/
def spanIsometry : columnSpan A ≃ₗᵢ[ℝ] E n :=
  ((stdOrthonormalBasis ℝ (columnSpan A)).reindex (finCongr (finrank_columnSpan A hA))).repr

/-- The transported columns in the new orthonormal coordinates. -/
def transportedBasis : Module.Basis (Fin n) ℝ (E n) :=
  (spanBasis A hA).map (spanIsometry A hA).toLinearEquiv

/-- The full-rank real basis used for the geometric theorems. -/
def basis : Basis n where
  mat := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix (transportedBasis A hA)
  det_ne_zero :=
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.isUnit_det (transportedBasis A hA)).ne_zero

/-- The column correspondence preserves the input ordering. -/
theorem spanIsometry_basis (j : Fin n) :
    spanIsometry A hA (spanBasis A hA j) = (basis A hA).realBasis j := by
  change transportedBasis A hA j = _
  ext i
  rw [Basis.realBasis_apply, Matrix.toLpLin_apply]
  simp [basis, Module.Basis.toMatrix_apply]

theorem point_eq_sum_columns (z : Fin n → ℤ) :
    point A z = ∑ j, z j • column A j := by
  ext i
  simp [point, column, Matrix.mulVec, dotProduct, mul_comm]

theorem point_mem_columnSpan (z : Fin n → ℤ) : point A z ∈ columnSpan A := by
  rw [point_eq_sum_columns]
  exact Submodule.sum_mem _ fun j _ =>
    (columnSpan A).smul_of_tower_mem (z j) (Submodule.subset_span (Set.mem_range_self j))

/-- The original CVP point, with its membership in the real column span. -/
def spanPoint (z : Fin n → ℤ) : columnSpan A :=
  ⟨point A z, point_mem_columnSpan A z⟩

@[simp] theorem coe_spanPoint (z : Fin n → ℤ) :
    (spanPoint A z : Ambient m) = point A z := rfl

theorem spanPoint_eq_sum (z : Fin n → ℤ) :
    spanPoint A z = ∑ j, z j • spanBasis A hA j := by
  apply Subtype.ext
  simp only [coe_spanPoint, point_eq_sum_columns, Submodule.coe_sum,
    Submodule.coe_smul_of_tower, coe_spanBasis]

/-- The same integer coefficients give corresponding points under the isometry. -/
theorem spanIsometry_point (z : Fin n → ℤ) :
    spanIsometry A hA (spanPoint A z) = (basis A hA).point z := by
  rw [spanPoint_eq_sum A hA, Basis.point_eq_sum, map_sum]
  simp only [map_zsmul, spanIsometry_basis]

/-- The isometry identifies the two lattices as sets of points. -/
theorem spanIsometry_mem_points_iff (x : columnSpan A) :
    spanIsometry A hA x ∈ (basis A hA).points ↔ (x : Ambient m) ∈ lattice A := by
  rw [Basis.mem_points_iff]
  constructor
  · rintro ⟨z, hz⟩
    rw [← spanIsometry_point] at hz
    exact ⟨z, congrArg Subtype.val ((spanIsometry A hA).injective hz)⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, (spanIsometry_point A hA z).symm.trans
      (congrArg (spanIsometry A hA) (Subtype.ext hz))⟩

theorem basis_point_norm (z : Fin n → ℤ) :
    ‖(basis A hA).point z‖ = ‖point A z‖ := by
  rw [← spanIsometry_point, LinearIsometryEquiv.norm_map]
  rfl

theorem point_norm_sq (z : Fin n → ℤ) :
    ‖point A z‖ ^ 2 = (CVPBase.Distance.squared A 0 z : ℝ) := by
  have h : CVP.FixedMoves.residual A 0 z = point A z := by
    simp [CVP.FixedMoves.residual]
    rfl
  rw [← h, norm_residual_sq]

/-- The squared norm in intrinsic coordinates is exactly the rational CVP score. -/
theorem basis_point_norm_sq (z : Fin n → ℤ) :
    ‖(basis A hA).point z‖ ^ 2 = (CVPBase.Distance.squared A 0 z : ℝ) := by
  rw [basis_point_norm, point_norm_sq]

end CVPRelease.Isometry
