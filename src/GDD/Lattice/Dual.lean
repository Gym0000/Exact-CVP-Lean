module

/-
Copyright (c) 2026 FasterSVP and GDD formalization contributors. All rights reserved.
Released under Apache 2.0 license.
-/

public import GDD.Lattice.Basic
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Euclidean dual lattices and scaling

The intrinsic dual consists of the vectors whose inner products with all primal
lattice points are integers. For a column basis its generating matrix is the
inverse transpose. Scaling a lattice by a factor scales its dual by the inverse
factor.
-/

public section

namespace GDD.Lattice

open scoped InnerProductSpace Matrix Pointwise

variable {n : ℕ}

/-- The integer-pairing dual of an integer submodule. -/
noncomputable def dual (L : Submodule ℤ (E n)) : Submodule ℤ (E n) :=
  LinearMap.BilinForm.dualSubmodule (innerₗ (E n)) L

lemma mem_dual_iff {L : Submodule ℤ (E n)} {y : E n} :
    y ∈ dual L ↔ ∀ x ∈ L, ∃ k : ℤ, ⟪y, x⟫_ℝ = (k : ℝ) := by
  unfold dual
  simp only [LinearMap.BilinForm.mem_dualSubmodule, Submodule.mem_one]
  constructor
  · intro h x hx
    obtain ⟨k, hk⟩ := h x hx
    exact ⟨k, by simpa using hk.symm⟩
  · intro h x hx
    obtain ⟨k, hk⟩ := h x hx
    exact ⟨k, by simpa using hk.symm⟩

/-- The Euclidean inner product is nondegenerate as a real bilinear form. -/
lemma inner_nondegenerate (n : ℕ) : (innerₗ (E n)).Nondegenerate := by
  constructor
  · intro x hx
    exact inner_self_eq_zero.mp (hx x)
  · intro x hx
    exact inner_self_eq_zero.mp (hx x)

/-- The real basis biorthogonal to `b`. -/
noncomputable def dualRealBasis (b : Module.Basis (Fin n) ℝ (E n)) :
    Module.Basis (Fin n) ℝ (E n) :=
  LinearMap.BilinForm.dualBasis (innerₗ (E n)) (inner_nondegenerate n) b

lemma inner_dualRealBasis_basis (b : Module.Basis (Fin n) ℝ (E n)) (i j : Fin n) :
    ⟪dualRealBasis b i, b j⟫_ℝ = if j = i then 1 else 0 :=
  LinearMap.BilinForm.apply_dualBasis_left (inner_nondegenerate n) b i j

lemma inner_dualRealBasis (b : Module.Basis (Fin n) ℝ (E n)) (i : Fin n) (x : E n) :
    ⟪dualRealBasis b i, x⟫_ℝ = b.repr x i := by
  conv_lhs => rw [← b.sum_repr x]
  rw [inner_sum]
  simp_rw [inner_smul_right, inner_dualRealBasis_basis]
  simp

lemma dual_span (b : Module.Basis (Fin n) ℝ (E n)) :
    dual (Submodule.span ℤ (Set.range b)) = Submodule.span ℤ (Set.range (dualRealBasis b)) :=
  LinearMap.BilinForm.dualSubmodule_span_of_basis _ (inner_nondegenerate n) b

/-- An integer basis of a full-rank discrete submodule, indexed by the ambient dimension. -/
noncomputable def intBasisOfLattice (L : Submodule ℤ (E n)) [DiscreteTopology L]
    [IsZLattice ℝ L] : Module.Basis (Fin n) ℤ L :=
  Module.finBasisOfFinrankEq ℤ L (by rw [ZLattice.rank ℝ L, finrank_euclideanSpace_fin])

lemma dual_eq_span {L : Submodule ℤ (E n)} [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis (Fin n) ℤ L) :
    dual L = Submodule.span ℤ (Set.range (dualRealBasis (b.ofZLatticeBasis ℝ L))) :=
  (congrArg dual (b.ofZLatticeBasis_span ℝ L).symm).trans (dual_span _)

instance (L : Submodule ℤ (E n)) [DiscreteTopology L] [IsZLattice ℝ L] :
    DiscreteTopology (dual L) := by
  rw [dual_eq_span (intBasisOfLattice L)]
  infer_instance

instance (L : Submodule ℤ (E n)) [DiscreteTopology L] [IsZLattice ℝ L] :
    IsZLattice ℝ (dual L) := by
  constructor
  rw [dual_eq_span (intBasisOfLattice L)]
  exact IsZLattice.span_top

namespace Basis

/-- The inverse-transpose column basis. -/
noncomputable def dual (B : Basis n) : Basis n where
  mat := (B.mat⁻¹)ᵀ
  det_ne_zero := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mp (B.mat.isUnit_nonsing_inv_det
      (isUnit_iff_ne_zero.mpr B.det_ne_zero))

@[simp] lemma dual_mat (B : Basis n) : B.dual.mat = (B.mat⁻¹)ᵀ := by
  unfold dual
  rfl

private lemma inner_dual_column (B : Basis n) (i j : Fin n) :
    ⟪B.dual.realBasis i, B.realBasis j⟫_ℝ = if j = i then 1 else 0 := by
  rw [realBasis_apply, realBasis_apply, dual_mat, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  let b₀ := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hinv :
      (B.mat⁻¹).toEuclideanLin (B.mat.toEuclideanLin (EuclideanSpace.single j 1)) =
        EuclideanSpace.single j 1 := by
    change (B.mat⁻¹).toLin b₀ b₀ (B.mat.toLin b₀ b₀ _) = _
    rw [← Matrix.toLin_mul_apply b₀ b₀ b₀, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr B.det_ne_zero), Matrix.toLin_one, LinearMap.id_apply]
  rw [hinv, EuclideanSpace.inner_single_left]
  simp [PiLp.single_apply, eq_comm]

lemma dual_realBasis (B : Basis n) : B.dual.realBasis = dualRealBasis B.realBasis := by
  ext i : 1
  apply ext_inner_right ℝ
  intro x
  rw [inner_dualRealBasis]
  conv_lhs => rw [← B.realBasis.sum_repr x]
  rw [inner_sum]
  simp_rw [inner_smul_right, inner_dual_column]
  simp

/-- The inverse-transpose basis generates precisely the integer-pairing dual. -/
lemma dual_points (B : Basis n) : B.dual.points = Lattice.dual B.points := by
  rw [B.points_eq_span, dual_span, B.dual.points_eq_span, dual_realBasis]

/-- Scale the columns of the basis by a nonzero real number. -/
noncomputable def scale (B : Basis n) (r : ℝ) (hr : r ≠ 0) : Basis n where
  mat := r • B.mat
  det_ne_zero := by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hr) B.det_ne_zero

@[simp] lemma scale_mat (B : Basis n) {r : ℝ} (hr : r ≠ 0) :
    (B.scale r hr).mat = r • B.mat := by
  unfold scale
  rfl

lemma scale_point (B : Basis n) {r : ℝ} (hr : r ≠ 0) (z : Fin n → ℤ) :
    (B.scale r hr).point z = r • B.point z := by
  ext i
  simp [point_apply, Matrix.smul_mulVec]

lemma scale_points (B : Basis n) {r : ℝ} (hr : r ≠ 0) :
    ((B.scale r hr).points : Set (E n)) = r • (B.points : Set (E n)) := by
  ext x
  simp only [SetLike.mem_coe, mem_points_iff, scale_point, Set.mem_smul_set]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨B.point z, ⟨z, rfl⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, rfl⟩ := hy
    exact ⟨z, rfl⟩

lemma scale_covolume (B : Basis n) {r : ℝ} (hr : r ≠ 0) :
    (B.scale r hr).covolume = |r| ^ n * B.covolume := by
  rw [covolume_eq_abs_det, scale_mat, Matrix.det_smul, Fintype.card_fin, abs_mul, abs_pow,
    covolume_eq_abs_det]

private lemma inv_scale_mat (B : Basis n) {r : ℝ} (hr : r ≠ 0) :
    (r • B.mat)⁻¹ = r⁻¹ • B.mat⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hr, one_smul,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr B.det_ne_zero)]

lemma dual_scale (B : Basis n) {r : ℝ} (hr : r ≠ 0) :
    (B.scale r hr).dual = B.dual.scale r⁻¹ (inv_ne_zero hr) := by
  apply Basis.ext
  rw [dual_mat, scale_mat, inv_scale_mat B hr, Matrix.transpose_smul, scale_mat, dual_mat]

/-- The finer lattice `L/j` for a positive factor `j`. -/
noncomputable def div (B : Basis n) (j : ℝ) (hj : 0 < j) : Basis n :=
  B.scale j⁻¹ (inv_ne_zero hj.ne')

lemma div_points (B : Basis n) {j : ℝ} (hj : 0 < j) :
    ((B.div j hj).points : Set (E n)) = j⁻¹ • (B.points : Set (E n)) := by
  unfold div
  exact scale_points B _

/-- `(L/j)* = j • L*` as sets of Euclidean vectors. -/
lemma dual_div_points (B : Basis n) {j : ℝ} (hj : 0 < j) :
    (Lattice.dual (B.div j hj).points : Set (E n)) =
      j • (Lattice.dual B.points : Set (E n)) := by
  rw [← dual_points, ← dual_points, div, dual_scale, scale_points, inv_inv]

/-- `det(L/j) = j⁻ⁿ det(L)`. -/
lemma div_covolume (B : Basis n) {j : ℝ} (hj : 0 < j) :
    (B.div j hj).covolume = (j ^ n)⁻¹ * B.covolume := by
  rw [div, scale_covolume, abs_of_pos (inv_pos.mpr hj), inv_pow]

end Basis

end GDD.Lattice
