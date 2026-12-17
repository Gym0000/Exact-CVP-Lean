module

public import GDD.Sphere.Basic
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! # Positive-diagonal QR in column coordinates -/

public section

namespace GDD.External.BDGL

open GDD.Sphere InnerProductSpace MeasureTheory
open scoped RealInnerProductSpace

/-- A square matrix presented by its Euclidean column vectors. -/
abbrev GaussianMatrix (d : ℕ) := Fin d → Space d

/-- The orthogonal factor with positive diagonal in the triangular factor.
The singular branch uses the identity. -/
noncomputable def qr {d : ℕ} (g : GaussianMatrix d) : Space d ≃ₗᵢ[ℝ] Space d := by
  classical
  exact if LinearIndependent ℝ g then
    (gramSchmidtOrthonormalBasis (𝕜 := ℝ) (by simp) g).repr.symm
  else LinearIsometryEquiv.refl ℝ _

section

variable {d : ℕ}

/-- The fixed orthogonal map on a singular Gaussian matrix. -/
theorem qr_of_dependent (g : GaussianMatrix d) (hg : ¬ LinearIndependent ℝ g) :
    qr g = LinearIsometryEquiv.refl ℝ _ := by
  unfold qr
  rw [ite_eq_right hg]

private theorem gramSchmidt_map (U : Space d ≃ₗᵢ[ℝ] Space d) (g : GaussianMatrix d)
    (j : Fin d) : gramSchmidt ℝ (U ∘ g) j = U (gramSchmidt ℝ g j) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [gramSchmidt_def, gramSchmidt_def, map_sub, map_sum]
    simp only [Function.comp_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Submodule.starProjection_singleton, Submodule.starProjection_singleton,
      ih i (Finset.mem_Iio.mp hi), U.inner_map_map, U.norm_map, map_smul]

private theorem measurable_gramSchmidt {k : ℕ} (j : Fin k) :
    Measurable (fun g : Fin k → Space d ↦ gramSchmidt ℝ g j) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    conv in (gramSchmidt ℝ _ j) => rw [gramSchmidt_def]
    simp only [Submodule.starProjection_singleton]
    refine (measurable_pi_apply j).sub (Finset.measurable_sum _ fun i hi ↦ ?_)
    have hm : Measurable (fun g : Fin k → Space d ↦ gramSchmidt ℝ g i) :=
      ih i (Finset.mem_Iio.mp hi)
    exact ((Measurable.inner (𝕜 := ℝ) hm (measurable_pi_apply j)).div
      (hm.norm.pow_const _)).smul hm

@[fun_prop] private theorem measurable_normed (j : Fin d) :
    Measurable (fun g : GaussianMatrix d ↦ gramSchmidtNormed ℝ g j) := by
  unfold gramSchmidtNormed
  exact (measurable_gramSchmidt j).norm.inv.smul (measurable_gramSchmidt j)

private theorem independent_iff_residuals {k : ℕ} (g : Fin k → Space d) :
    LinearIndependent ℝ g ↔ ∀ j, gramSchmidt ℝ g j ≠ 0 := by
  refine ⟨fun h j ↦ gramSchmidt_ne_zero j h, fun h ↦ ?_⟩
  have ho : Orthonormal ℝ (gramSchmidtNormed ℝ g) := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [gramSchmidtNormed, norm_smul_inv_norm]
      exact h i
    · simp [gramSchmidtNormed, real_inner_smul_left, real_inner_smul_right,
        gramSchmidt_orthogonal ℝ g hij]
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← span_gramSchmidt ℝ g,
    ← span_gramSchmidtNormed_range]
  exact linearIndependent_iff_card_eq_finrank_span.mp ho.linearIndependent

/-- The full-rank branch of QR is a measurable subset of the matrix space. -/
theorem measurableSet_independent {k : ℕ} :
    MeasurableSet {g : Fin k → Space d | LinearIndependent ℝ g} := by
  simp_rw [independent_iff_residuals, Set.ofPred_forall]
  exact MeasurableSet.iInter (fun i ↦ (measurable_gramSchmidt i) (measurableSet_singleton 0).compl)

private theorem qrBasis_eq (g : GaussianMatrix d) (hg : LinearIndependent ℝ g) (j : Fin d) :
    gramSchmidtOrthonormalBasis (𝕜 := ℝ) (by simp) g j = gramSchmidtNormed ℝ g j := by
  apply gramSchmidtOrthonormalBasis_apply
  simp [gramSchmidtNormed, gramSchmidt_ne_zero j hg]

/-- On full-rank matrices the columns of the rotation are the normalized residuals. -/
theorem qr_column (g : GaussianMatrix d) (hg : LinearIndependent ℝ g) (j : Fin d) :
    qr g (EuclideanSpace.single j 1) = gramSchmidtNormed ℝ g j := by
  unfold qr
  rw [ite_eq_left hg]
  change (gramSchmidtOrthonormalBasis (𝕜 := ℝ) (by simp) g).repr.symm
    (EuclideanSpace.single j 1) = _
  rw [OrthonormalBasis.repr_symm_single, qrBasis_eq g hg]

/-- The coordinates of the triangular factor obtained from `qr`. -/
theorem qr_triangular (g : GaussianMatrix d) (hg : LinearIndependent ℝ g) {i j : Fin d}
    (hij : j < i) : ((qr g).symm (g j)) i = 0 := by
  unfold qr
  rw [ite_eq_left hg]
  exact gramSchmidtOrthonormalBasis_inv_triangular' _ g hij

/-- A diagonal coefficient of the triangular factor is the residual norm. -/
theorem qr_diagonal (g : GaussianMatrix d) (hg : LinearIndependent ℝ g) (i : Fin d) :
    ((qr g).symm (g i)) i = ‖gramSchmidt ℝ g i‖ := by
  unfold qr
  rw [ite_eq_left hg]
  change (gramSchmidtOrthonormalBasis (𝕜 := ℝ) (by simp) g).repr (g i) i = _
  rw [OrthonormalBasis.repr_apply_apply, qrBasis_eq g hg, gramSchmidtNormed,
    real_inner_smul_left]
  have he : ⟪gramSchmidt ℝ g i, g i⟫ = ‖gramSchmidt ℝ g i‖ ^ 2 := by
    conv_lhs => rw [gramSchmidt_def'' ℝ g i]
    rw [inner_add_right, real_inner_self_eq_norm_sq, inner_sum]
    simp only [real_inner_smul_right]
    rw [Finset.sum_eq_zero, add_zero]
    intro j hj
    rw [gramSchmidt_orthogonal ℝ g (Finset.mem_Iio.mp hj).ne', mul_zero]
  change ‖gramSchmidt ℝ g i‖⁻¹ * ⟪gramSchmidt ℝ g i, g i⟫ = ‖gramSchmidt ℝ g i‖
  rw [he, pow_two, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i hg)),
    one_mul]

/-- Positive-diagonal QR commutes with left orthogonal multiplication at full rank. -/
theorem qr_comp (U : Space d ≃ₗᵢ[ℝ] Space d) (g : GaussianMatrix d)
    (hg : LinearIndependent ℝ g) : qr (U ∘ g) = (qr g).trans U := by
  have hUg : LinearIndependent ℝ (U ∘ g) := hg.map' U.toLinearEquiv.toLinearMap
    (LinearMap.ker_eq_bot.mpr U.injective)
  apply LinearIsometryEquiv.toLinearEquiv_injective
  apply LinearEquiv.toLinearMap_injective
  apply (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext
  intro j
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.trans_apply]
  rw [qr_column _ hUg, qr_column _ hg]
  simp only [gramSchmidtNormed, gramSchmidt_map, U.norm_map, map_smul]

@[fun_prop] theorem measurable_qr_apply :
    Measurable (fun p : GaussianMatrix d × Space d ↦ qr p.1 p.2) := by
  classical
  let S : Set (GaussianMatrix d × Space d) := {p | LinearIndependent ℝ p.1}
  have hS : MeasurableSet S := measurableSet_independent.preimage measurable_fst
  have hEq : (fun p : GaussianMatrix d × Space d ↦ qr p.1 p.2) =
      S.piecewise (fun p ↦ ∑ j, p.2 j • gramSchmidtNormed ℝ p.1 j) Prod.snd := by
    funext p
    by_cases hp : LinearIndependent ℝ p.1
    · unfold qr
      simp only [ite_eq_left hp, Set.piecewise, show p ∈ S from hp, ite_true]
      change (gramSchmidtOrthonormalBasis (𝕜 := ℝ) (by simp) p.1).repr.symm p.2 = _
      rw [← OrthonormalBasis.sum_repr_symm]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [qrBasis_eq _ hp]
    · unfold qr
      simp only [ite_eq_right hp, Set.piecewise, show p ∉ S from hp, ite_false]
      rfl
  rw [hEq]
  apply Measurable.piecewise hS _ measurable_snd
  exact Finset.measurable_sum _ fun j _ ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp measurable_snd).smul
      ((measurable_normed j).comp measurable_fst)

@[fun_prop] theorem measurable_qr_symm_apply :
    Measurable (fun p : GaussianMatrix d × Space d ↦ (qr p.1).symm p.2) := by
  classical
  let S : Set (GaussianMatrix d × Space d) := {p | LinearIndependent ℝ p.1}
  have hS : MeasurableSet S := measurableSet_independent.preimage measurable_fst
  have hEq : (fun p : GaussianMatrix d × Space d ↦ (qr p.1).symm p.2) = S.piecewise
      (fun p ↦ WithLp.toLp 2 fun j ↦ ⟪gramSchmidtNormed ℝ p.1 j, p.2⟫) Prod.snd := by
    funext p
    by_cases hp : LinearIndependent ℝ p.1
    · unfold qr
      simp only [ite_eq_left hp, Set.piecewise, show p ∈ S from hp, ite_true]
      ext j
      change (gramSchmidtOrthonormalBasis (𝕜 := ℝ) (by simp) p.1).repr p.2 j = _
      rw [OrthonormalBasis.repr_apply_apply, qrBasis_eq _ hp]
    · unfold qr
      simp only [ite_eq_right hp, Set.piecewise, show p ∉ S from hp, ite_false]
      rfl
  rw [hEq]
  apply Measurable.piecewise hS _ measurable_snd
  apply (PiLp.continuous_toLp _ _).measurable.comp
  exact measurable_pi_iff.mpr fun j ↦ ((measurable_normed j).comp measurable_fst).inner measurable_snd

end
end GDD.External.BDGL
