module

/-
Copyright (c) 2026 GDD formalization contributors. All rights reserved.
Released under Apache 2.0 license.
-/

public import GDD.Gaussian.Fourier
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Shifted Poisson summation for lattice Gaussians

In lattice coordinates, the translated mass descends to a continuous function on
the unit torus. Unfolding the sum across a fundamental domain gives its Fourier
coefficients. The Euclidean Gaussian Fourier transform evaluates each coefficient,
and absolute summability gives the Fourier series at every translate.
-/

public section

namespace GDD.Gaussian

open GDD.Lattice MeasureTheory UnitAddTorus
open scoped Real InnerProductSpace Topology

section Torus

variable {d : Type*}

/-- The coordinatewise quotient map onto the unit torus. -/
private noncomputable def torusProj (d : Type*) : C(d → ℝ, UnitAddTorus d) :=
  ⟨fun x i ↦ (x i : UnitAddCircle), by fun_prop⟩

@[simp] private lemma torusProj_apply (x : d → ℝ) (i : d) : torusProj d x i = (x i : UnitAddCircle) := rfl

private lemma isQuotientMap_torusProj : Topology.IsQuotientMap (torusProj d) :=
  (IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap

private lemma exists_int_of_torusProj_eq {x y : d → ℝ} (h : torusProj d x = torusProj d y) :
    ∃ k : d → ℤ, x = y + fun i ↦ (k i : ℝ) := by
  have hi : ∀ i, ∃ k : ℤ, x i = y i + k := by
    intro i
    have h1 : ((x i : ℝ) : UnitAddCircle) = (y i : UnitAddCircle) := congrFun h i
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h1
    obtain ⟨k, hk⟩ := h1
    refine ⟨-k, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hk
    push_cast
    linarith
  choose k hk using hi
  exact ⟨k, funext hk⟩

private lemma factorsThrough_torusProj (F : C(d → ℝ, ℂ))
    (hF : ∀ x (k : d → ℤ), F (x + fun i ↦ (k i : ℝ)) = F x) :
    Function.FactorsThrough F (torusProj d) := fun x y hxy ↦ by
  obtain ⟨k, rfl⟩ := exists_int_of_torusProj_eq hxy
  exact hF y k

/-- Descend a continuous integer-periodic function to the torus. -/
private noncomputable def torusLift (F : C(d → ℝ, ℂ))
    (hF : ∀ x (k : d → ℤ), F (x + fun i ↦ (k i : ℝ)) = F x) : C(UnitAddTorus d, ℂ) :=
  isQuotientMap_torusProj.lift F (factorsThrough_torusProj F hF)

private lemma torusLift_apply (F : C(d → ℝ, ℂ))
    (hF : ∀ x (k : d → ℤ), F (x + fun i ↦ (k i : ℝ)) = F x) (x : d → ℝ) :
    torusLift F hF (torusProj d x) = F x :=
  DFunLike.congr_fun (isQuotientMap_torusProj.lift_comp F (factorsThrough_torusProj F hF)) x

private lemma mFourier_torusProj [Fintype d] (m : d → ℤ) (x : d → ℝ) :
    mFourier m (torusProj d x) = Complex.exp (2 * π * Complex.I * ∑ i, (m i : ℝ) * x i) := by
  simp only [mFourier, ContinuousMap.coe_mk, torusProj_apply, fourier_coe_apply,
    Complex.ofReal_one, div_one]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The two unit boxes differ on a volume-zero boundary. -/
private lemma box_Ioc_ae_eq_Ico [Fintype d] :
    ({x : d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} : Set (d → ℝ))
      =ᵐ[volume] {x | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1} := by
  have h1 : ({x : d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} : Set (d → ℝ))
      = Set.pi Set.univ fun _ ↦ Set.Ioc 0 1 := by ext; simp
  have h2 : ({x : d → ℝ | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1} : Set (d → ℝ))
      = Set.pi Set.univ fun _ ↦ Set.Ico 0 1 := by ext; simp
  rw [h1, h2]
  exact Measure.ae_eq_set_pi fun _ _ ↦ Ico_ae_eq_Ioc.symm

end Torus

variable {n : ℕ}

section Lattice

variable (Γ : Submodule ℤ (E n))

/-- The volume factor `tⁿ / det Γ`. -/
noncomputable def volumeFactor (t : ℝ) : ℝ := t ^ n / ZLattice.covolume Γ

lemma volumeFactor_eq (t : ℝ) : volumeFactor Γ t = t ^ n / ZLattice.covolume Γ := by
  unfold volumeFactor
  rfl

variable [DiscreteTopology Γ] [IsZLattice ℝ Γ]

lemma volumeFactor_pos {t : ℝ} (ht : 0 < t) : 0 < volumeFactor Γ t :=
  div_pos (pow_pos ht n) (ZLattice.covolume_pos Γ volume)

theorem summable_dualWeight {t : ℝ} (ht : 0 < t) :
    Summable fun y : dual Γ ↦ dualWeight t (y : E n) := by
  simpa only [dualWeight_eq_rho_inv] using summable_rho (dual Γ) (inv_pos.mpr ht)

theorem summable_poisson_norm {t : ℝ} (ht : 0 < t) (a : E n) :
    Summable fun y : dual Γ ↦ ‖(dualWeight t (y : E n) : ℂ) * phase y a‖ := by
  simpa only [norm_mul, norm_phase, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (dualWeight_nonneg _)] using summable_dualWeight Γ ht

private lemma setIntegral_phase_mul_theta {t : ℝ} (ht : 0 < t) {D : Set (E n)}
    (hD : IsAddFundamentalDomain Γ D volume) {y : E n} (hy : y ∈ dual Γ) :
    (∫ x in D, phase (-y) x * (theta Γ t x : ℂ))
      = ∫ x, phase (-y) x * (rho t x : ℂ) := by
  have : MeasurableConstVAdd Γ (E n) :=
    inferInstanceAs (MeasurableConstVAdd Γ.toAddSubgroup (E n))
  have : VAddInvariantMeasure Γ (E n) volume :=
    inferInstanceAs (VAddInvariantMeasure Γ.toAddSubgroup (E n) volume)
  let f : E n → ℂ := fun x ↦ phase (-y) x * (rho t x : ℂ)
  have hint : Integrable f := integrable_rho_mul_phase ht y
  have hcont : Continuous f := by
    simp only [f, phase_eq_exp, rho_eq_exp]
    fun_prop
  have hsum (x : E n) : phase (-y) x * (theta Γ t x : ℂ) = ∑' z : Γ, f (z +ᵥ x) := by
    rw [theta_eq_tsum, Complex.ofReal_tsum, ← tsum_mul_left]
    refine tsum_congr fun z ↦ ?_
    simp only [f, Submodule.vadd_def, vadd_eq_add, phase_neg_add_lattice hy z.2, add_comm x]
  simp_rw [hsum]
  rw [integral_tsum (f := fun (z : Γ) (x : E n) ↦ f (z +ᵥ x))
    (fun z ↦ (hcont.comp (continuous_const_vadd z)).aestronglyMeasurable),
    ← hD.integral_eq_tsum'' f hint]
  rw [← hD.lintegral_eq_tsum'' (fun x ↦ ‖f x‖ₑ)]
  exact hint.hasFiniteIntegral.ne

section Coordinates

variable {Γ} (bZ : Module.Basis (Fin n) ℤ Γ)

/-- Real coordinates in a lattice basis. -/
private noncomputable def coordMeas : (Fin n → ℝ) ≃ᵐ E n :=
  (bZ.ofZLatticeBasis ℝ Γ).equivFunL.symm.toHomeomorph.toMeasurableEquiv

private lemma coordMeas_apply (x : Fin n → ℝ) :
    coordMeas bZ x = (bZ.ofZLatticeBasis ℝ Γ).equivFun.symm x := rfl

private lemma repr_coordMeas (x : Fin n → ℝ) (i : Fin n) :
    (bZ.ofZLatticeBasis ℝ Γ).repr (coordMeas bZ x) i = x i := by
  rw [coordMeas_apply, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

private lemma map_coordMeas_volume :
    Measure.map (coordMeas bZ) volume
      = (ENNReal.ofReal (ZLattice.covolume Γ))⁻¹ • (volume : Measure (E n)) := by
  ext s hs
  rw [Measure.map_apply (coordMeas bZ).measurable hs, smul_apply, smul_eq_mul]
  have : coordMeas bZ ⁻¹' s = (bZ.ofZLatticeBasis ℝ Γ).equivFun '' s := by
    ext x
    simp only [Set.mem_preimage, coordMeas_apply, Set.mem_image]
    constructor
    · intro hx
      exact ⟨_, hx, LinearEquiv.apply_symm_apply _ _⟩
    · rintro ⟨w, hw, rfl⟩
      rwa [LinearEquiv.symm_apply_apply]
  rw [this, ZLattice.volume_image_eq_volume_div_covolume' Γ bZ hs.nullMeasurableSet,
    ENNReal.div_eq_inv_mul]

private lemma preimage_coordMeas_fundamentalDomain :
    coordMeas bZ ⁻¹' ZSpan.fundamentalDomain (bZ.ofZLatticeBasis ℝ Γ)
      = {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1} := by
  ext x
  simp only [Set.mem_preimage, ZSpan.mem_fundamentalDomain, repr_coordMeas, Set.mem_ofPred_eq]

private lemma coordMeas_int_mem (k : Fin n → ℤ) : coordMeas bZ (fun i ↦ (k i : ℝ)) ∈ Γ := by
  rw [coordMeas_apply, Module.Basis.equivFun_symm_apply]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [Module.Basis.ofZLatticeBasis_apply, Int.cast_smul_eq_zsmul]
  exact Submodule.smul_mem _ _ (bZ i).2

private noncomputable def dualCoords (b : Module.Basis (Fin n) ℝ (E n)) :
    (Fin n → ℤ) ≃ Submodule.span ℤ (Set.range (dualRealBasis b)) :=
  ((dualRealBasis b).restrictScalars ℤ).equivFun.symm.toEquiv

private lemma dualCoords_val (b : Module.Basis (Fin n) ℝ (E n)) (m : Fin n → ℤ) :
    (dualCoords b m : E n) = ∑ i, (m i : ℝ) • dualRealBasis b i := by
  unfold dualCoords
  simp [Module.Basis.equivFun_symm_apply, Int.cast_smul_eq_zsmul]

private lemma inner_dualCoords (b : Module.Basis (Fin n) ℝ (E n)) (m : Fin n → ℤ) (x : E n) :
    ⟪(dualCoords b m : E n), x⟫_ℝ = ∑ i, (m i : ℝ) * b.repr x i := by
  simp [dualCoords_val, sum_inner, real_inner_smul_left, inner_dualRealBasis]

private lemma dualCoords_mem (m : Fin n → ℤ) :
    (dualCoords (bZ.ofZLatticeBasis ℝ Γ) m : E n) ∈ dual Γ := by
  rw [dual_eq_span bZ]
  exact (dualCoords (bZ.ofZLatticeBasis ℝ Γ) m).2

private noncomputable def thetaCoord {t : ℝ} (ht : 0 < t) : C(Fin n → ℝ, ℂ) :=
  ⟨fun x ↦ (theta Γ t (coordMeas bZ x) : ℂ), Complex.continuous_ofReal.comp
    ((continuous_theta Γ ht).comp (bZ.ofZLatticeBasis ℝ Γ).equivFunL.symm.continuous)⟩

private lemma thetaCoord_apply {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ) :
    thetaCoord bZ ht x = (theta Γ t (coordMeas bZ x) : ℂ) := rfl

private lemma thetaCoord_add_int {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ) (k : Fin n → ℤ) :
    thetaCoord bZ ht (x + fun i ↦ (k i : ℝ)) = thetaCoord bZ ht x := by
  rw [thetaCoord_apply, thetaCoord_apply, coordMeas_apply, map_add, ← coordMeas_apply,
    ← coordMeas_apply, theta_add_mem Γ _ (coordMeas_int_mem bZ k)]

private noncomputable def thetaTorus {t : ℝ} (ht : 0 < t) : C(UnitAddTorus (Fin n), ℂ) :=
  torusLift (thetaCoord bZ ht) (thetaCoord_add_int bZ ht)

private lemma thetaTorus_torusProj {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ) :
    thetaTorus bZ ht (torusProj (Fin n) x) = (theta Γ t (coordMeas bZ x) : ℂ) :=
  torusLift_apply _ _ x

private lemma mFourierCoeff_thetaTorus {t : ℝ} (ht : 0 < t) (m : Fin n → ℤ) :
    mFourierCoeff (thetaTorus bZ ht) m =
      ((volumeFactor Γ t * dualWeight t (dualCoords (bZ.ofZLatticeBasis ℝ Γ) m : E n) : ℝ) : ℂ) := by
  let y : E n := dualCoords (bZ.ofZLatticeBasis ℝ Γ) m
  have hpt (x : Fin n → ℝ) : (mFourier (-m) fun i ↦ (x i : UnitAddCircle)) •
      thetaTorus bZ ht (fun i ↦ (x i : UnitAddCircle)) =
        phase (-y) (coordMeas bZ x) * (theta Γ t (coordMeas bZ x) : ℂ) := by
    change mFourier (-m) (torusProj (Fin n) x) • thetaTorus bZ ht (torusProj (Fin n) x) = _
    rw [mFourier_torusProj, thetaTorus_torusProj, smul_eq_mul, phase_eq_exp, inner_neg_left]
    simp only [y, inner_dualCoords, repr_coordMeas, Pi.neg_apply, Int.cast_neg, neg_mul,
      Finset.sum_neg_distrib]
    congr 2
    push_cast
    ring
  have hmap := setIntegral_map_equiv (μ := volume) (coordMeas bZ)
    (fun w ↦ phase (-y) w * (theta Γ t w : ℂ))
    (ZSpan.fundamentalDomain (bZ.ofZLatticeBasis ℝ Γ))
  rw [preimage_coordMeas_fundamentalDomain] at hmap
  rw [mFourierCoeff_eq_integral _ m 0]
  simp only [Pi.zero_apply, zero_add]
  simp_rw [hpt]
  rw [setIntegral_congr_set box_Ioc_ae_eq_Ico, ← hmap, map_coordMeas_volume,
    Measure.restrict_smul, integral_smul_measure,
    setIntegral_phase_mul_theta Γ ht (ZLattice.isAddFundamentalDomain bZ volume)
      (dualCoords_mem bZ m),
    integral_rho_mul_phase ht, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (ZLattice.covolume_pos Γ volume).le, Complex.real_smul]
  simp only [volumeFactor_eq]
  push_cast
  ring

private lemma summable_mFourierCoeff_thetaTorus {t : ℝ} (ht : 0 < t) :
    Summable (mFourierCoeff (thetaTorus bZ ht)) := by
  have heq : mFourierCoeff (thetaTorus bZ ht) = fun m ↦
      ((volumeFactor Γ t * dualWeight t (dualCoords (bZ.ofZLatticeBasis ℝ Γ) m : E n) : ℝ) : ℂ) :=
    funext (mFourierCoeff_thetaTorus bZ ht)
  rw [heq, Complex.summable_ofReal]
  apply Summable.mul_left
  have h := summable_dualWeight Γ ht
  rw [dual_eq_span bZ] at h
  exact h.comp_injective (dualCoords (bZ.ofZLatticeBasis ℝ Γ)).injective

private lemma hasSum_thetaCoords {t : ℝ} (ht : 0 < t) (a : E n) :
    HasSum (fun m : Fin n → ℤ ↦
      (volumeFactor Γ t : ℂ) * (dualWeight t (dualCoords (bZ.ofZLatticeBasis ℝ Γ) m : E n) : ℂ) *
        phase (dualCoords (bZ.ofZLatticeBasis ℝ Γ) m : E n) a) (theta Γ t a : ℂ) := by
  let b := bZ.ofZLatticeBasis ℝ Γ
  let x : Fin n → ℝ := b.equivFun a
  have hx : coordMeas bZ x = a := by
    rw [coordMeas_apply, show x = b.equivFun a from rfl, LinearEquiv.symm_apply_apply]
  have h := hasSum_mFourier_series_apply_of_summable
    (summable_mFourierCoeff_thetaTorus bZ ht) (torusProj (Fin n) x)
  rw [thetaTorus_torusProj, hx] at h
  convert h using 1
  funext m
  rw [mFourierCoeff_thetaTorus, mFourier_torusProj, phase_eq_exp,
    smul_eq_mul, Complex.ofReal_mul, inner_dualCoords]
  simp only [x, b, Module.Basis.equivFun_apply]
  push_cast
  ring_nf

end Coordinates

/-- The absolutely convergent inverse Fourier expansion on the dual lattice. -/
theorem hasSum_poisson_shifted {t : ℝ} (ht : 0 < t) (a : E n) :
    HasSum (fun y : dual Γ ↦ (volumeFactor Γ t : ℂ) * (dualWeight t (y : E n) : ℂ) *
      phase y a) (theta Γ t a : ℂ) := by
  let bZ := intBasisOfLattice Γ
  rw [dual_eq_span bZ, ← (dualCoords (bZ.ofZLatticeBasis ℝ Γ)).hasSum_iff]
  exact hasSum_thetaCoords bZ ht a

/-- Shifted Poisson summation, with the positive phase of the inverse Fourier series. -/
theorem poisson_shifted {t : ℝ} (ht : 0 < t) (a : E n) :
    (theta Γ t a : ℂ) =
      (volumeFactor Γ t : ℂ) * ∑' y : dual Γ, (dualWeight t (y : E n) : ℂ) * phase y a := by
  rw [← (hasSum_poisson_shifted Γ ht a).tsum_eq, ← tsum_mul_left]
  exact tsum_congr fun _ ↦ mul_assoc _ _ _

/-- The real Fourier expansion, obtained by taking real parts. -/
theorem poisson_shifted_cos {t : ℝ} (ht : 0 < t) (a : E n) :
    theta Γ t a = volumeFactor Γ t *
      ∑' y : dual Γ, dualWeight t (y : E n) * Real.cos (2 * π * ⟪(y : E n), a⟫_ℝ) := by
  have h := Complex.hasSum_re (hasSum_poisson_shifted Γ ht a)
  simp only [← Complex.ofReal_mul, Complex.re_ofReal_mul, phase_re, Complex.ofReal_re] at h
  rw [← h.tsum_eq, ← tsum_mul_left]
  exact tsum_congr fun _ ↦ mul_assoc _ _ _

end Lattice

/-- Shifted Poisson summation in the matrix basis representation. -/
theorem poisson_shifted_basis (B : Lattice.Basis n) {t : ℝ} (ht : 0 < t) (a : E n) :
    (rhoSet t (translate B.points a) : ℂ) =
      ((t ^ n / B.covolume : ℝ) : ℂ) *
        ∑' y : B.dual.points, (Real.exp (-π * t ^ 2 * ‖(y : E n)‖ ^ 2) : ℂ) *
          Complex.exp ((↑(2 * π * ⟪(y : E n), a⟫_ℝ) : ℂ) * Complex.I) := by
  rw [← theta_eq_rhoSet_translate, poisson_shifted B.points ht, volumeFactor_eq,
    B.covolume_points, B.dual_points]
  simp only [dualWeight_eq_exp, phase_eq_exp]

end GDD.Gaussian
