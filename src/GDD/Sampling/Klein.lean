module

public import GDD.Sampling.Geometry
public import GDD.Sampling.Reverse
public import GDD.Sampling.Scalar
import GDD.Prob.Target

/-! # The ideal sequential Klein/GPV proposal and its joint mass -/

public section

noncomputable section

open GDD.Lattice
open scoped ENNReal Real

namespace GDD.Sampling

variable {n : ℕ}

/-- The product of scalar normalizers along a particular coordinate history. -/
def gpvNormalizer (B : Basis n) (R : ℝ) (p : E n) (z : Fin n → ℤ) : ℝ :=
  ∏ i, scalarTheta (gsWidth B R i) (gsCenter B p i z)

theorem gpvNormalizer_eq (B : Basis n) (R : ℝ) (p : E n) (z : Fin n → ℤ) :
    gpvNormalizer B R p z = ∏ i, scalarTheta (gsWidth B R i) (gsCenter B p i z) := by
  unfold gpvNormalizer
  rfl

theorem gpvNormalizer_pos (B : Basis n) {R : ℝ} (hR : 0 < R) (p : E n) (z : Fin n → ℤ) :
    0 < gpvNormalizer B R p z := by
  rw [gpvNormalizer_eq]
  exact Finset.prod_pos (fun i _ ↦ scalarTheta_pos (gsWidth_pos B hR i) _)

/-- At coordinate `i`, draw the ideal integer Gaussian with the center
computed from the coordinates strictly after `i`. -/
def gpvCoordinates (B : Basis n) {R : ℝ} (hR : 0 < R) (p : E n) : PMF (Fin n → ℤ) :=
  reversePMF 0 n (fun i z ↦ scalarPMF (gsWidth_pos B hR i) (gsCenter B p i z))

theorem gpvCoordinates_eq (B : Basis n) {R : ℝ} (hR : 0 < R) (p : E n) :
    gpvCoordinates B hR p =
      reversePMF 0 n (fun i z ↦ scalarPMF (gsWidth_pos B hR i) (gsCenter B p i z)) := by
  unfold gpvCoordinates
  rfl

theorem gpvCoordinates_apply_product (B : Basis n) {R : ℝ} (hR : 0 < R) (p : E n) (z : Fin n → ℤ) :
    gpvCoordinates B hR p z =
      ∏ i, scalarPMF (gsWidth_pos B hR i) (gsCenter B p i z) (z i) := by
  rw [gpvCoordinates_eq, reversePMF_apply]
  rw [readsSuffix_iff]
  intro i v w h
  rw [gsCenter_readsSuffix B p i v w h]

/-- The Gaussian numerators of all scalar draws combine into the ambient Gaussian weight. -/
theorem prod_gpvWeight (B : Basis n) {R : ℝ} (hR : 0 < R) (p : E n) (z : Fin n → ℤ) :
    (∏ i, scalarWeight (gsWidth B R i) (gsCenter B p i z) (z i)) = Gaussian.rho R (p + B.point z) := by
  rw [Gaussian.rho_eq_exp, gsEnergy B p z]
  simp_rw [scalarWeight_eq]
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [gsWidth_eq]
  field_simp [hR.ne', norm_ne_zero_iff.mpr (gsVector_ne_zero B i)]

theorem gpvCoordinates_apply (B : Basis n) {R : ℝ} (hR : 0 < R) (p : E n) (z : Fin n → ℤ) :
    gpvCoordinates B hR p z =
      ENNReal.ofReal (Gaussian.rho R (p + B.point z) / gpvNormalizer B R p z) := by
  rw [gpvCoordinates_apply_product, gpvNormalizer_eq]
  simp_rw [scalarPMF_apply]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ div_nonneg (scalarWeight_pos _ _ _).le
    (scalarTheta_pos (gsWidth_pos B hR i) _).le), Finset.prod_div_distrib, prod_gpvWeight B hR]

/-- The uncorrected GPV proposal, as a law on the ambient space. -/
def gpvProposal (B : Basis n) {R : ℝ} (hR : 0 < R) (p : E n) : PMF (E n) :=
  (gpvCoordinates B hR p).map (fun z ↦ p + B.point z)

theorem mem_translate_iff_exists_coordinates (B : Basis n) (p x : E n) :
    x ∈ translate B.points p ↔ ∃ z : Fin n → ℤ, p + B.point z = x := by
  rw [mem_translate_iff, B.mem_points_iff]
  exact exists_congr (fun z ↦ by rw [add_comm p, eq_sub_iff_add_eq])

theorem gpvProposal_apply (B : Basis n) {R : ℝ} (hR : 0 < R) (p : E n) (z : Fin n → ℤ) :
    gpvProposal B hR p (p + B.point z) =
      ENNReal.ofReal (Gaussian.rho R (p + B.point z) / gpvNormalizer B R p z) := by
  rw [gpvProposal, Prob.map_apply_of_injective _ (fun _ _ h ↦ B.point_injective (add_left_cancel h)),
    gpvCoordinates_apply]

theorem gpvProposal_support (B : Basis n) {R : ℝ} (hR : 0 < R) (p : E n) :
    (gpvProposal B hR p).support = translate B.points p := by
  ext x
  rw [gpvProposal, PMF.mem_support_map_iff, mem_translate_iff_exists_coordinates]
  constructor
  · rintro ⟨z, _, hz⟩
    exact ⟨z, hz⟩
  · rintro ⟨z, rfl⟩
    refine ⟨z, ?_, rfl⟩
    rw [PMF.mem_support_iff, gpvCoordinates_apply]
    exact (ENNReal.ofReal_pos.mpr (div_pos (Gaussian.rho_pos _ _) (gpvNormalizer_pos B hR p z))).ne'

end GDD.Sampling
