module

public import GDD.Gaussian.Scalar
public import GDD.Prob.Basic

/-! # One-dimensional discrete Gaussian laws -/

public section

open scoped ENNReal Real

namespace GDD.Sampling

/-- The unnormalized mass of the integer `k` at width `s` and center `c`. -/
noncomputable def scalarWeight (s c : ℝ) (k : ℤ) : ℝ :=
  Real.exp (-π * ((k : ℝ) - c) ^ 2 / s ^ 2)

theorem scalarWeight_eq (s c : ℝ) (k : ℤ) :
    scalarWeight s c k = Real.exp (-π * ((k : ℝ) - c) ^ 2 / s ^ 2) := by
  unfold scalarWeight
  rfl

theorem scalarWeight_pos (s c : ℝ) (k : ℤ) : 0 < scalarWeight s c k :=
  Real.exp_pos _

theorem summable_scalarWeight {s : ℝ} (hs : 0 < s) (c : ℝ) :
    Summable (scalarWeight s c) := by
  have hbound (k : ℤ) : scalarWeight s c k ≤
      Real.exp (π * ‖-c‖ ^ 2 / s ^ 2) * scalarWeight (√2 * s) 0 k := by
    simpa only [scalarWeight_eq, Gaussian.rho_eq_exp, Real.norm_eq_abs, sq_abs,
      neg_add_eq_sub, sub_zero] using Gaussian.rho_add_le s (-c) (k : ℝ)
  have hsum : Summable (scalarWeight (√2 * s) 0) := by
    exact (Gaussian.summable_scalar_gaussian (show 0 < √2 * s by positivity)).congr
      (fun k ↦ by rw [scalarWeight_eq, sub_zero])
  exact Summable.of_nonneg_of_le (fun k ↦ (scalarWeight_pos s c k).le) hbound (hsum.mul_left _)

/-- The normalizer `θ_s(c)` for the law on all integers. -/
noncomputable def scalarTheta (s c : ℝ) : ℝ := ∑' k : ℤ, scalarWeight s c k

theorem scalarTheta_eq (s c : ℝ) : scalarTheta s c = ∑' k : ℤ, scalarWeight s c k := by
  unfold scalarTheta
  rfl

/-- The normalizer after restricting the legal integers to `S`. -/
noncomputable def scalarThetaOn (S : Set ℤ) (s c : ℝ) : ℝ :=
  ∑' k : ℤ, S.indicator (scalarWeight s c) k

theorem scalarThetaOn_eq (S : Set ℤ) (s c : ℝ) :
    scalarThetaOn S s c = ∑' k : ℤ, S.indicator (scalarWeight s c) k := by
  unfold scalarThetaOn
  rfl

@[simp] theorem scalarThetaOn_univ (s c : ℝ) :
    scalarThetaOn Set.univ s c = scalarTheta s c := by
  simp [scalarThetaOn, scalarTheta]

theorem scalarThetaOn_pos {S : Set ℤ} (hS : S.Nonempty) {s : ℝ} (hs : 0 < s) (c : ℝ) :
    0 < scalarThetaOn S s c := by
  obtain ⟨k, hk⟩ := hS
  have hn : ∀ j, 0 ≤ S.indicator (scalarWeight s c) j :=
    fun j ↦ Set.indicator_nonneg (fun _ _ ↦ (scalarWeight_pos s c _).le) _
  have h := ((summable_scalarWeight hs c).indicator S).le_tsum k (fun j _ ↦ hn j)
  rw [Set.indicator_of_mem hk] at h
  exact (scalarWeight_pos s c k).trans_le h

theorem scalarTheta_pos {s : ℝ} (hs : 0 < s) (c : ℝ) : 0 < scalarTheta s c := by
  simpa using scalarThetaOn_pos (S := Set.univ) Set.univ_nonempty hs c

/-- The normalized scalar law with support `S`, as a mass function on `ℤ`. -/
noncomputable def scalarPMFOn {S : Set ℤ} (hS : S.Nonempty) {s : ℝ} (hs : 0 < s) (c : ℝ) :
    PMF ℤ :=
  ⟨fun k ↦ ENNReal.ofReal (S.indicator (scalarWeight s c) k / scalarThetaOn S s c), by
    have hθ := scalarThetaOn_pos hS hs c
    have hn : ∀ k, 0 ≤ S.indicator (scalarWeight s c) k / scalarThetaOn S s c :=
      fun k ↦ div_nonneg (Set.indicator_nonneg (fun _ _ ↦ (scalarWeight_pos s c _).le) _) hθ.le
    have hsum := ((summable_scalarWeight hs c).indicator S).div_const (scalarThetaOn S s c)
    apply CompleteLattice.summable.hasSum_iff.mpr
    rw [← ENNReal.ofReal_tsum_of_nonneg hn hsum, tsum_div_const, ← scalarThetaOn_eq,
      div_self hθ.ne', ENNReal.ofReal_one]⟩

theorem scalarPMFOn_apply {S : Set ℤ} (hS : S.Nonempty) {s : ℝ} (hs : 0 < s) (c : ℝ) (k : ℤ) :
    scalarPMFOn hS hs c k =
      ENNReal.ofReal (S.indicator (scalarWeight s c) k / scalarThetaOn S s c) := by
  unfold scalarPMFOn
  rfl

/-- The ideal discrete Gaussian on all integers. -/
noncomputable def scalarPMF {s : ℝ} (hs : 0 < s) (c : ℝ) : PMF ℤ :=
  scalarPMFOn (S := Set.univ) Set.univ_nonempty hs c

theorem scalarPMF_apply {s : ℝ} (hs : 0 < s) (c : ℝ) (k : ℤ) :
    scalarPMF hs c k = ENNReal.ofReal (scalarWeight s c k / scalarTheta s c) := by
  simp [scalarPMF, scalarPMFOn_apply]

theorem nonzeroIntegers_nonempty : ({k : ℤ | k ≠ 0} : Set ℤ).Nonempty := ⟨1, by simp⟩

/-- The centered discrete Gaussian on the nonzero integers. -/
noncomputable def nonzeroScalarPMF {s : ℝ} (hs : 0 < s) : PMF ℤ :=
  scalarPMFOn nonzeroIntegers_nonempty hs 0

theorem nonzeroScalarPMF_apply {s : ℝ} (hs : 0 < s) (k : ℤ) :
    nonzeroScalarPMF hs k =
      if k = 0 then 0 else ENNReal.ofReal (scalarWeight s 0 k / (scalarTheta s 0 - 1)) := by
  classical
  have hθ : scalarTheta s 0 = 1 + scalarThetaOn {k | k ≠ 0} s 0 := by
    rw [scalarTheta_eq, (summable_scalarWeight hs 0).tsum_eq_add_tsum_ite 0, scalarThetaOn_eq]
    congr 1
    · simp [scalarWeight_eq]
    · apply tsum_congr
      intro j
      by_cases hj : j = 0 <;> simp [hj]
  have hθ' : scalarThetaOn {k | k ≠ 0} s 0 = scalarTheta s 0 - 1 := by linarith
  rw [nonzeroScalarPMF, scalarPMFOn_apply, hθ']
  by_cases hk : k = 0 <;> simp [hk]

end GDD.Sampling
