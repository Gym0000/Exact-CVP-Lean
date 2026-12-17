module

public import GDD.Sampling.ScalarWindow
public import GDD.Prob.TV

/-! # Relative weights, truncation, and the retained Gaussian mass -/

public section

noncomputable section

open scoped ENNReal Real

namespace GDD.Sampling

/-- Calculate the difference of squared distances over the squared width in exact rational arithmetic. -/
def scalarRelativeExponent (d : ScalarDomain) (q : ℚ) (k : ℤ) : ℚ :=
  (((k : ℚ) - d.center) ^ 2 - ((d.mode : ℚ) - d.center) ^ 2) / q

theorem scalarRelativeExponent_cast (d : ScalarDomain) (q : ℚ) (k : ℤ) :
    (scalarRelativeExponent d q k : ℝ) =
      (((k : ℝ) - (d.center : ℝ)) ^ 2 - ((d.mode : ℝ) - (d.center : ℝ)) ^ 2) / (q : ℝ) := by
  unfold scalarRelativeExponent
  push_cast
  rfl

theorem scalarRelativeExponent_nonneg (d : ScalarDomain) {q : ℚ} (hq : 0 < q)
    {k : ℤ} (hk : d.legal k) : 0 ≤ scalarRelativeExponent d q k := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (d.mode_distance_le hk) 2
  rw [sq_abs, sq_abs] at h
  have he : (0 : ℝ) ≤ (scalarRelativeExponent d q k : ℝ) := by
    rw [scalarRelativeExponent_cast]
    exact div_nonneg (sub_nonneg.mpr h) (by exact_mod_cast hq.le)
  exact_mod_cast he

/-- The rejection weight after dividing by the mass at the legal mode. -/
def scalarRelativeWeight (d : ScalarDomain) (q : ℚ) (k : ℤ) : ℝ :=
  Real.exp (-π * (scalarRelativeExponent d q k : ℝ))

theorem scalarRelativeWeight_eq (d : ScalarDomain) (q : ℚ) (k : ℤ) :
    scalarRelativeWeight d q k = Real.exp (-π * (scalarRelativeExponent d q k : ℝ)) := by
  unfold scalarRelativeWeight
  rfl

theorem scalarRelativeWeight_pos (d : ScalarDomain) (q : ℚ) (k : ℤ) :
    0 < scalarRelativeWeight d q k := Real.exp_pos _

theorem scalarRelativeWeight_le_one (d : ScalarDomain) {q : ℚ} (hq : 0 < q) {k : ℤ}
    (hk : d.legal k) : scalarRelativeWeight d q k ≤ 1 := by
  rw [scalarRelativeWeight_eq, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le)
    (by exact_mod_cast scalarRelativeExponent_nonneg d hq hk)

@[simp] theorem scalarRelativeWeight_mode (d : ScalarDomain) (q : ℚ) :
    scalarRelativeWeight d q d.mode = 1 := by
  simp [scalarRelativeWeight_eq, scalarRelativeExponent]

theorem scalarRelativeWeight_eq_ratio (d : ScalarDomain) {q : ℚ} (hq : 0 < q) (k : ℤ) :
    scalarRelativeWeight d q k =
      scalarWeight (√(q : ℝ)) d.center k / scalarWeight (√(q : ℝ)) d.center d.mode := by
  rw [scalarRelativeWeight_eq, scalarRelativeExponent_cast, scalarWeight_eq, scalarWeight_eq,
    Real.sq_sqrt (by exact_mod_cast hq.le), ← Real.exp_sub]
  congr 1
  ring

theorem summable_scalarRelativeWeight (d : ScalarDomain) {q : ℚ} (hq : 0 < q) :
    Summable (scalarRelativeWeight d q) := by
  have hs : 0 < √(q : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hq)
  exact ((summable_scalarWeight hs d.center).div_const _).congr
    (fun k ↦ (scalarRelativeWeight_eq_ratio d hq k).symm)

theorem scalarMode_mem_window (d : ScalarDomain) {b T : ℕ} (hb : 0 < b) (hT : 0 < T) :
    d.mode ∈ scalarWindow d b T := by
  rw [mem_scalarWindow_iff]
  refine ⟨d.mode_legal, d.mode_distance_le_one.trans ?_⟩
  exact_mod_cast (show 0 < scalarRadius b T by rw [scalarRadius_eq]; positivity)

/-- The sum of relative weights on a set of integers. -/
def scalarRelativeMass (d : ScalarDomain) (q : ℚ) (S : Set ℤ) : ℝ :=
  ∑' k : ℤ, S.indicator (scalarRelativeWeight d q) k

theorem scalarRelativeMass_eq (d : ScalarDomain) (q : ℚ) (S : Set ℤ) :
    scalarRelativeMass d q S = ∑' k : ℤ, S.indicator (scalarRelativeWeight d q) k := by
  unfold scalarRelativeMass
  rfl

theorem scalarRelativeMass_nonneg (d : ScalarDomain) (q : ℚ) (S : Set ℤ) :
    0 ≤ scalarRelativeMass d q S := by
  rw [scalarRelativeMass_eq]
  exact tsum_nonneg (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ (scalarRelativeWeight_pos d q _).le) _)

theorem scalarRelativeMass_mono (d : ScalarDomain) {q : ℚ} (hq : 0 < q) {A B : Set ℤ} (h : A ⊆ B) :
    scalarRelativeMass d q A ≤ scalarRelativeMass d q B := by
  rw [scalarRelativeMass_eq, scalarRelativeMass_eq]
  have hs := summable_scalarRelativeWeight d hq
  apply (hs.indicator A).tsum_le_tsum _ (hs.indicator B)
  intro k
  by_cases hk : k ∈ A
  · rw [Set.indicator_of_mem hk, Set.indicator_of_mem (h hk)]
  · rw [Set.indicator_of_notMem hk]
    exact Set.indicator_nonneg (fun j _ ↦ (scalarRelativeWeight_pos d q j).le) k

theorem scalarRelativeMass_eq_theta (d : ScalarDomain) {q : ℚ} (hq : 0 < q) (S : Set ℤ) :
    scalarRelativeMass d q S =
      scalarThetaOn S (√(q : ℝ)) d.center / scalarWeight (√(q : ℝ)) d.center d.mode := by
  classical
  rw [scalarRelativeMass_eq, scalarThetaOn_eq, ← tsum_div_const]
  apply tsum_congr
  intro k
  by_cases hk : k ∈ S <;> simp [hk, scalarRelativeWeight_eq_ratio d hq]

theorem scalarRelativeMass_pos (d : ScalarDomain) {q : ℚ} (hq : 0 < q) {S : Set ℤ} (hS : S.Nonempty) :
    0 < scalarRelativeMass d q S := by
  rw [scalarRelativeMass_eq_theta d hq]
  exact div_pos (scalarThetaOn_pos hS (Real.sqrt_pos.mpr (by exact_mod_cast hq)) _)
    (scalarWeight_pos _ _ _)

theorem scalarPMFOn_apply_relativeWeight (d : ScalarDomain) {q : ℚ} (hq : 0 < q)
    {S : Set ℤ} (hS : S.Nonempty) (k : ℤ) :
    (scalarPMFOn hS (Real.sqrt_pos.mpr (by exact_mod_cast hq : (0 : ℝ) < (q : ℝ))) d.center k).toReal =
      S.indicator (scalarRelativeWeight d q) k / scalarRelativeMass d q S := by
  rw [scalarPMFOn_apply, ENNReal.toReal_ofReal (div_nonneg
    (Set.indicator_nonneg (fun _ _ ↦ (scalarWeight_pos _ _ _).le) k)
    (scalarThetaOn_pos hS (Real.sqrt_pos.mpr (by exact_mod_cast hq)) _).le),
    scalarRelativeMass_eq_theta d hq]
  by_cases hk : k ∈ S
  · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk, scalarRelativeWeight_eq_ratio d hq]
    field_simp [(scalarWeight_pos (√(q : ℝ)) d.center d.mode).ne']
  · simp [hk]

theorem scalarLegal_nonempty (d : ScalarDomain) : ({k | d.legal k} : Set ℤ).Nonempty :=
  ⟨d.mode, d.mode_legal⟩

/-- The ideal full-domain law for a rational squared width and either scalar domain. -/
def scalarIdeal (d : ScalarDomain) {q : ℚ} (hq : 0 < q) : PMF ℤ :=
  scalarPMFOn (scalarLegal_nonempty d)
    (Real.sqrt_pos.mpr (by exact_mod_cast hq : (0 : ℝ) < (q : ℝ))) d.center

theorem scalarIdeal_apply (d : ScalarDomain) {q : ℚ} (hq : 0 < q) (k : ℤ) :
    (scalarIdeal d hq k).toReal =
      ({j | d.legal j} : Set ℤ).indicator (scalarRelativeWeight d q) k /
        scalarRelativeMass d q {j | d.legal j} := by
  rw [scalarIdeal]
  exact scalarPMFOn_apply_relativeWeight d hq (scalarLegal_nonempty d) k

theorem scalarWindow_nonempty (d : ScalarDomain) {b T : ℕ} (hb : 0 < b) (hT : 0 < T) :
    (scalarWindow d b T).Nonempty := ⟨d.mode, scalarMode_mem_window d hb hT⟩

/-- The ideal law conditioned to the chosen integer window. -/
def scalarTruncated (d : ScalarDomain) {q : ℚ} (hq : 0 < q) {b T : ℕ}
    (hb : 0 < b) (hT : 0 < T) : PMF ℤ :=
  scalarPMFOn (scalarWindow_nonempty d hb hT)
    (Real.sqrt_pos.mpr (by exact_mod_cast hq : (0 : ℝ) < (q : ℝ))) d.center

theorem scalarTruncated_apply (d : ScalarDomain) {q : ℚ} (hq : 0 < q) {b T : ℕ}
    (hb : 0 < b) (hT : 0 < T) (k : ℤ) :
    (scalarTruncated d hq hb hT k).toReal =
      (scalarWindow d b T).indicator (scalarRelativeWeight d q) k /
        scalarRelativeMass d q (scalarWindow d b T) := by
  rw [scalarTruncated]
  exact scalarPMFOn_apply_relativeWeight d hq (scalarWindow_nonempty d hb hT) k

/-- Truncation costs the single discarded probability, bounded using the retained normalizer. -/
theorem tvDist_scalarTruncated_le (d : ScalarDomain) {q : ℚ} (hq : 0 < q) {b T : ℕ}
    (hb : 0 < b) (hT : 0 < T) :
    Prob.tvDist (scalarTruncated d hq hb hT) (scalarIdeal d hq) ≤
      scalarRelativeMass d q ({k | d.legal k} \ scalarWindow d b T) /
        scalarRelativeMass d q (scalarWindow d b T) := by
  classical
  let A : Set ℤ := {k | d.legal k}
  let I := scalarWindow d b T
  have hIA : I ⊆ A := fun k hk ↦ (mem_scalarWindow_iff _ _ _ _ |>.mp hk).1
  have hI := scalarRelativeMass_pos d hq (scalarWindow_nonempty d hb hT)
  have hA := scalarRelativeMass_pos d hq (scalarLegal_nonempty d)
  have hmon := scalarRelativeMass_mono d hq hIA
  have hp (k : ℤ) :
      max ((scalarIdeal d hq k).toReal - (scalarTruncated d hq hb hT k).toReal) 0 =
        (A \ I).indicator (scalarRelativeWeight d q) k / scalarRelativeMass d q A := by
    rw [scalarIdeal_apply, scalarTruncated_apply]
    change max (A.indicator _ k / scalarRelativeMass d q A -
      I.indicator _ k / scalarRelativeMass d q I) 0 = _
    by_cases hk : k ∈ I
    · rw [Set.indicator_of_mem hk, Set.indicator_of_mem (hIA hk)]
      have hne : k ∉ A \ I := fun h ↦ h.2 hk
      rw [Set.indicator_of_notMem hne, zero_div, max_eq_right]
      exact sub_nonpos.mpr (div_le_div_of_nonneg_left (scalarRelativeWeight_pos d q k).le hI hmon)
    · rw [Set.indicator_of_notMem hk, zero_div, sub_zero]
      by_cases ha : k ∈ A
      · rw [Set.indicator_of_mem ha, Set.indicator_of_mem (show k ∈ A \ I from ⟨ha, hk⟩),
          max_eq_left (div_nonneg (scalarRelativeWeight_pos d q k).le hA.le)]
      · simp [ha, show k ∉ A \ I from fun h ↦ ha h.1]
  rw [Prob.tvDist_comm, Prob.tvDist_eq_tsum_posDiff]
  simp_rw [hp]
  rw [tsum_div_const, ← scalarRelativeMass_eq]
  exact div_le_div_of_nonneg_left (scalarRelativeMass_nonneg _ _ _) hI hmon

end GDD.Sampling
