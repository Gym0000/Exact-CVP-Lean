module

/-
Copyright (c) 2026 GDD and SVP+DGS formalization contributors. All rights reserved.
Released under Apache 2.0 license.
-/

public import GDD.Gaussian.Poisson
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-! # Gram–Schmidt widths and suffix centers for reverse lattice sampling -/

public section

noncomputable section

open GDD.Lattice
open InnerProductSpace
open scoped InnerProductSpace Matrix NNReal

namespace GDD.Sampling

variable {n : ℕ}

/-- The Gram–Schmidt vector of the `i`-th column of `B`. -/
def gsVector (B : Basis n) (i : Fin n) : E n := gramSchmidt ℝ B.realBasis i

theorem gsVector_eq (B : Basis n) (i : Fin n) :
    gsVector B i = gramSchmidt ℝ B.realBasis i := by
  unfold gsVector
  rfl

theorem gsVector_ne_zero (B : Basis n) (i : Fin n) : gsVector B i ≠ 0 := by
  rw [gsVector_eq]
  exact gramSchmidt_ne_zero i B.realBasis.linearIndependent

/-- `G = maxᵢ ‖bᵢ*‖`, with value zero in rank zero. -/
def gsMax (B : Basis n) : ℝ :=
  (Finset.univ.sup fun i : Fin n ↦ (⟨‖gsVector B i‖, norm_nonneg _⟩ : ℝ≥0) : ℝ≥0)

theorem norm_gsVector_le_gsMax (B : Basis n) (i : Fin n) : ‖gsVector B i‖ ≤ gsMax B := by
  unfold gsMax
  exact_mod_cast Finset.le_sup (f := fun j : Fin n ↦ (⟨‖gsVector B j‖, norm_nonneg _⟩ : ℝ≥0))
    (Finset.mem_univ i)

/-- The defining equation of `gsMax`, published for modules that cannot unfold it. -/
theorem gsMax_eq_sup (B : Basis n) :
    gsMax B =
      ((Finset.univ.sup fun j : Fin n =>
        (⟨‖gsVector B j‖, norm_nonneg _⟩ : ℝ≥0) : ℝ≥0) : ℝ) := by
  unfold gsMax
  rfl

/-- The width (s_i = R / ‖b_i^*‖) of the `i`-th scalar draw. -/
def gsWidth (B : Basis n) (R : ℝ) (i : Fin n) : ℝ := R / ‖gsVector B i‖

theorem gsWidth_eq (B : Basis n) (R : ℝ) (i : Fin n) :
    gsWidth B R i = R / ‖gsVector B i‖ := by
  unfold gsWidth
  rfl

theorem gsWidth_pos (B : Basis n) {R : ℝ} (hR : 0 < R) (i : Fin n) :
    0 < gsWidth B R i := by
  rw [gsWidth_eq]
  exact div_pos hR (norm_pos_iff.mpr (gsVector_ne_zero B i))

/-- The scalar center computed from the residual `-p - ∑_{j>i} zⱼ bⱼ`. -/
def gsCenter (B : Basis n) (p : E n) (i : Fin n) (z : Fin n → ℤ) : ℝ :=
  -⟪gsVector B i, p + ∑ j ∈ Finset.Ioi i, z j • B.realBasis j⟫_ℝ / ‖gsVector B i‖ ^ 2

theorem gsCenter_eq (B : Basis n) (p : E n) (i : Fin n) (z : Fin n → ℤ) :
    gsCenter B p i z =
      -⟪gsVector B i, p + ∑ j ∈ Finset.Ioi i, z j • B.realBasis j⟫_ℝ / ‖gsVector B i‖ ^ 2 := by
  unfold gsCenter
  rfl

theorem gsCenter_readsSuffix (B : Basis n) (p : E n) (i : Fin n) (z w : Fin n → ℤ)
    (h : ∀ j, i < j → z j = w j) : gsCenter B p i z = gsCenter B p i w := by
  have hs : (∑ j ∈ Finset.Ioi i, z j • B.realBasis j) =
      ∑ j ∈ Finset.Ioi i, w j • B.realBasis j :=
    Finset.sum_congr rfl fun j hj ↦ by rw [h j (Finset.mem_Ioi.mp hj)]
  rw [gsCenter_eq, gsCenter_eq, hs]

private theorem gsInner_lt (B : Basis n) {i j : Fin n} (h : j < i) :
    ⟪gsVector B i, B.realBasis j⟫_ℝ = 0 := by
  rw [gsVector_eq]
  exact gramSchmidt_inv_triangular ℝ B.realBasis h

private theorem gsInner_diag (B : Basis n) (i : Fin n) :
    ⟪gsVector B i, B.realBasis i⟫_ℝ = ‖gsVector B i‖ ^ 2 := by
  conv_lhs => rw [gsVector_eq]; rhs; rw [gramSchmidt_def'' ℝ B.realBasis i]
  rw [gsVector_eq, inner_add_right, inner_sum, real_inner_self_eq_norm_sq]
  refine add_eq_left.mpr (Finset.sum_eq_zero fun j hj ↦ ?_)
  rw [real_inner_smul_right, gramSchmidt_orthogonal ℝ B.realBasis (Finset.mem_Iio.mp hj).ne',
    mul_zero]

private theorem gsInner_point (B : Basis n) (p : E n) (z : Fin n → ℤ) (i : Fin n) :
    ⟪gsVector B i, p + B.point z⟫_ℝ =
      ((z i : ℝ) - gsCenter B p i z) * ‖gsVector B i‖ ^ 2 := by
  have hs : (∑ j ∈ Finset.univ.erase i, ⟪gsVector B i, z j • B.realBasis j⟫_ℝ) =
      ∑ j ∈ Finset.Ioi i, ⟪gsVector B i, z j • B.realBasis j⟫_ℝ := by
    symm
    refine Finset.sum_subset (fun j hj ↦ Finset.mem_erase.mpr
      ⟨(Finset.mem_Ioi.mp hj).ne', Finset.mem_univ j⟩) ?_
    intro j hj hji
    have hlt : j < i := lt_of_le_of_ne (le_of_not_gt (Finset.mem_Ioi.not.mp hji))
      (Finset.mem_erase.mp hj).1
    rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, gsInner_lt B hlt, mul_zero]
  rw [B.point_eq_sum, gsCenter_eq, inner_add_right, inner_sum, inner_add_right, inner_sum,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i), hs, ← Int.cast_smul_eq_zsmul ℝ,
    real_inner_smul_right, gsInner_diag]
  field_simp [norm_ne_zero_iff.mpr (gsVector_ne_zero B i)]
  ring

private noncomputable def gsONB (B : Basis n) : OrthonormalBasis (Fin n) ℝ (E n) :=
  gramSchmidtOrthonormalBasis (𝕜 := ℝ) (by simp) B.realBasis

private theorem gsONB_apply (B : Basis n) (i : Fin n) :
    gsONB B i = ‖gsVector B i‖⁻¹ • gsVector B i := by
  rw [gsONB, gsVector_eq]
  apply gramSchmidtOrthonormalBasis_apply
  simp [gramSchmidtNormed, gramSchmidt_ne_zero i B.realBasis.linearIndependent]

private theorem gsONB_repr_point (B : Basis n) (p : E n) (z : Fin n → ℤ) (i : Fin n) :
    (gsONB B).repr (p + B.point z) i = ((z i : ℝ) - gsCenter B p i z) * ‖gsVector B i‖ := by
  rw [OrthonormalBasis.repr_apply_apply, gsONB_apply, real_inner_smul_left, gsInner_point]
  field_simp [norm_ne_zero_iff.mpr (gsVector_ne_zero B i)]

/-- Pythagoras in the normalized Gram–Schmidt frame gives the GPV energy identity. -/
theorem gsEnergy (B : Basis n) (p : E n) (z : Fin n → ℤ) :
    ‖p + B.point z‖ ^ 2 = ∑ i, ((z i : ℝ) - gsCenter B p i z) ^ 2 * ‖gsVector B i‖ ^ 2 := by
  rw [← (gsONB B).repr.norm_map (p + B.point z), EuclideanSpace.real_norm_sq_eq]
  simp_rw [gsONB_repr_point, mul_pow]

/-- The covolume is the product of the Gram–Schmidt lengths of the actual basis. -/
theorem covolume_eq_prod_gsNorm (B : Basis n) :
    B.covolume = ∏ i, ‖gsVector B i‖ := by
  let std := EuclideanSpace.basisFun (Fin n) ℝ
  have hmat : std.toBasis.toMatrix B.realBasis = B.mat := by
    ext i j
    simp [Module.Basis.toMatrix_apply, B.realBasis_apply, Matrix.toLpLin_apply, std]
  have hdiag (i : Fin n) : ⟪gsONB B i, B.realBasis i⟫_ℝ = ‖gsVector B i‖ := by
    rw [gsONB_apply, real_inner_smul_left, gsInner_diag]
    field_simp [norm_ne_zero_iff.mpr (gsVector_ne_zero B i)]
  have hdet : (gsONB B).toBasis.det B.realBasis = ∏ i, ‖gsVector B i‖ := by
    rw [show (gsONB B).toBasis.det B.realBasis = ∏ i, ⟪gsONB B i, B.realBasis i⟫_ℝ by
      exact gramSchmidtOrthonormalBasis_det (by simp) B.realBasis]
    simp_rw [hdiag]
  have hunit : |std.toBasis.det (gsONB B).toBasis| = 1 := by
    rw [OrthonormalBasis.coe_toBasis, ← Real.norm_eq_abs]
    exact std.det_to_matrix_orthonormalBasis (gsONB B)
  rw [B.covolume_eq_abs_det, ← hmat, ← Module.Basis.det_apply,
    ← Module.Basis.det_mul_det std.toBasis (gsONB B).toBasis B.realBasis, abs_mul, hunit, one_mul,
    hdet, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)]

/-- The product of the widths is the paper's `V_R = R^n / det Γ`. -/
theorem prod_gsWidth_eq_volumeFactor (B : Basis n) (R : ℝ) :
    ∏ i, gsWidth B R i = Gaussian.volumeFactor B.points R := by
  simp [gsWidth, Finset.prod_div_distrib, Gaussian.volumeFactor_eq, B.covolume_points,
    covolume_eq_prod_gsNorm]

end GDD.Sampling
