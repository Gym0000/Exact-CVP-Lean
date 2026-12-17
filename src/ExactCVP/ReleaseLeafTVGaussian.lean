import ExactCVP.ReleaseLeafTVReverse
import GDD.Sampling.Klein
import GDD.Sampling.ScalarTheta

/-!
# Gaussian coordinates

The variation of the product of scalar normalizers follows from a common
width threshold, uniformly in every real shift and reverse history. The
threshold parameter may be larger than the dimension to reduce the error.
-/

noncomputable section

namespace CVPRelease.LeafTV

open GDD.Prob GDD.Sampling GDD.Lattice

variable {n N : ℕ} {P : Type*}

/-- Multiply relative bounds with total scalar error at most half the desired
product error. Bernoulli's inequality controls the lower side. -/
theorem product_bounds {a b : Fin n → ℝ} {d ε : ℝ}
    (hb : ∀ i, 0 < b i) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hε : ε ≤ 1 / 4) (hbudget : (n : ℝ) * d ≤ ε / 2)
    (h : ∀ i, |a i / b i - 1| ≤ d) :
    (∏ i, b i) * (1 - ε) ≤ ∏ i, a i ∧ (∏ i, a i) ≤ (∏ i, b i) * (1 + ε) := by
  have h0 : 0 ≤ (n : ℝ) * d := mul_nonneg (Nat.cast_nonneg n) hd
  have hlo (i : Fin n) : 1 + -d ≤ a i / b i := by linarith only [(abs_le.mp (h i)).1]
  have hhi (i : Fin n) : a i / b i ≤ 1 + d := by linarith only [(abs_le.mp (h i)).2]
  have hl : 1 - ε ≤ ∏ i, a i / b i := by
    calc
      _ ≤ 1 + (n : ℝ) * -d := by linarith only [h0, hbudget]
      _ ≤ (1 + -d) ^ n := one_add_mul_le_pow (by linarith only [hd']) n
      _ = ∏ _i : Fin n, (1 + -d) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by linarith only [hd']) (fun i _ => hlo i)
  have hu : (∏ i, a i / b i) ≤ 1 + ε := by
    calc
      _ ≤ ∏ _i : Fin n, (1 + d) :=
        Finset.prod_le_prod₀ (fun i _ => le_trans (by linarith only [hd']) (hlo i))
          (fun i _ => hhi i)
      _ ≤ Real.exp (∑ _i : Fin n, d) := Real.prod_one_add_le_exp_sum _ (fun _ => hd)
      _ = Real.exp ((n : ℝ) * d) := by simp
      _ ≤ Real.exp (ε / 2) := Real.exp_le_exp.mpr hbudget
      _ ≤ 1 / (1 - ε / 2) := Real.exp_bound_div_one_sub_of_interval
        (h0.trans hbudget) (by linarith only [hε])
      _ ≤ 1 + ε := by
        apply (div_le_iff₀ (by linarith only [hε] : 0 < 1 - ε / 2)).2
        have hε0 : 0 ≤ ε := by linarith only [h0, hbudget]
        nlinarith only [mul_nonneg hε0 (show 0 ≤ 1 - ε by linarith only [hε])]
  rw [Finset.prod_div_distrib] at hl hu
  have hp : 0 < ∏ i, b i := Finset.prod_pos fun i _ => hb i
  rw [mul_comm _ (1 - ε), mul_comm _ (1 + ε)]
  exact ⟨(le_div_iff₀ hp).mp hl, (div_le_iff₀ hp).mp hu⟩

/-- A rank-independent choice of flatness parameter for every scalar draw. -/
theorem gpvNormalizer_bounds_of_wide (B : Basis n) {s ε : ℝ} (hs : 0 < s)
    (hε : ε ≤ 1 / 4) (hN : 0 < N) (hbudget : (n : ℝ) * (1 / (3 * (N : ℝ))) ≤ ε / 2)
    (hwide : gsMax B * scalarWidthThreshold N ≤ s) (u : E n) (z : Fin n → ℤ) :
    GDD.Gaussian.volumeFactor B.points s * (1 - ε) ≤ gpvNormalizer B s u z ∧
    gpvNormalizer B s u z ≤ GDD.Gaussian.volumeFactor B.points s * (1 + ε) := by
  rw [← prod_gsWidth_eq_volumeFactor B s, gpvNormalizer_eq]
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hd : 1 / (3 * (N : ℝ)) ≤ 1 := by
    rw [div_le_iff₀ (by positivity : 0 < 3 * (N : ℝ))]
    linarith only [hN']
  refine product_bounds (gsWidth_pos B hs) (by positivity) hd hε hbudget fun i => ?_
  apply scalarTheta_relative_error hN (gsWidth_pos B hs i)
  rw [gsWidth_eq, le_div_iff₀ (norm_pos_iff.mpr (gsVector_ne_zero B i)), mul_comm]
  exact (mul_le_mul_of_nonneg_right (norm_gsVector_le_gsMax B i)
    (scalarWidthThreshold_nonneg N)).trans hwide

/-- The actual GDD Gaussian reverse law. A suffix selects the ambient shift.
Its numerator is the ambient Gaussian at the resulting affine point. -/
def gpvLaw (B : Basis n) {s : ℝ} (hs : 0 < s) (shift : P → E n) (ε : ℝ)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 4)
    (hflat : ∀ p z, GDD.Gaussian.volumeFactor B.points s * (1 - ε) ≤
        gpvNormalizer B s (shift p) z ∧
      gpvNormalizer B s (shift p) z ≤ GDD.Gaussian.volumeFactor B.points s * (1 + ε)) :
    ReverseLaw P (Fin n → ℤ) where
  draw p := gpvCoordinates B hs (shift p)
  f p z := GDD.Gaussian.rho s (shift p + B.point z)
  G p z := gpvNormalizer B s (shift p) z
  D := GDD.Gaussian.volumeFactor B.points s
  ε := ε
  D_pos := GDD.Gaussian.volumeFactor_pos B.points hs
  ε_nonneg := hε
  ε_le := hε'
  bounds := hflat
  mass p z := by
    rw [gpvCoordinates_apply, ENNReal.toReal_ofReal]
    exact div_nonneg (GDD.Gaussian.rho_pos _ _).le (gpvNormalizer_pos B hs _ _).le

/-- Construct the Gaussian law from a width inequality, without assuming a
product bound or a formula for the mass of any lattice coset. -/
def wideGPV (B : Basis n) {s : ℝ} (hs : 0 < s) (shift : P → E n) (ε : ℝ)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 4)
    (hN : 0 < N) (hbudget : (n : ℝ) * (1 / (3 * (N : ℝ))) ≤ ε / 2)
    (hwide : gsMax B * scalarWidthThreshold N ≤ s) : ReverseLaw P (Fin n → ℤ) :=
  gpvLaw B hs shift ε hε hε' fun p => gpvNormalizer_bounds_of_wide B hs hε' hN hbudget hwide
    (shift p)

/-- Check a finite-table implementation by comparing its integer draws to
the Gram–Schmidt scalar Gaussians, including at adaptive suffixes. -/
theorem wideGPV_tableGuarantee (B : Basis n) {s : ℝ} (hs : 0 < s) (shift : P → E n)
    {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 4)
    (hN : 0 < N) (hbudget : (n : ℝ) * (1 / (3 * (N : ℝ))) ≤ ε / 2)
    (hwide : gsMax B * scalarWidthThreshold N ≤ s)
    {W : Weights P} {S : Finset P} {μ : PMF P} {τ δ : ℝ}
    (hS : 0 < ∑ p ∈ S, W.w p) (htail : W.omitted S ≤ τ)
    (hfirst : tvDist μ (W.table S hS).pmf ≤ δ)
    (r : P → Fin n → (Fin n → ℤ) → PMF ℤ) (η : Fin n → ℝ)
    (hstep : ∀ p ∈ (W.table S hS).pmf.support, ∀ i z,
      tvDist (r p i z) (scalarPMF (gsWidth_pos B hs i) (gsCenter B (shift p) i z)) ≤ η i) :
    TableGuarantee W (wideGPV B hs shift ε hε hε' hN hbudget hwide)
      S μ (fun p => reversePMF 0 n (r p)) τ δ (∑ i, η i) :=
  TableGuarantee.of_reversePMF 0
    (fun p i z => scalarPMF (gsWidth_pos B hs i) (gsCenter B (shift p) i z)) r
    (fun p => gpvCoordinates_eq B hs (shift p)) hS htail hfirst η hstep

end CVPRelease.LeafTV
