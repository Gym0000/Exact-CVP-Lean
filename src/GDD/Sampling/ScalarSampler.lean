module

public import GDD.Sampling.ScalarBudget
public import GDD.Sampling.CappedRejection
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The finite scalar sampler and its total variation guarantee -/

public section

noncomputable section

open scoped Real

namespace GDD.Sampling

/-- Bounded scalar rejection with a per-candidate dyadic numerator. The
arguments `q` and `δ` are the squared width and the TV tolerance. -/
def scalarSampler (d : ScalarDomain) (q δ : ℚ) (h : ℕ) (a : ℤ → ℕ) : PMF ℤ :=
  let b := scalarCeilWidth q
  let T := scalarBudgetT δ
  let roll := scalarAttemptRoll (scalarIndexBits d b T) h
  cappedRejection (roll.map (scalarAttemptBits d b T h a)) d.mode (scalarBudgetJ T)

/-- The finite sampler law is the pushforward of the independent finite bit blocks
under the first-success runner. -/
theorem scalarSampler_eq_firstAccepted (d : ScalarDomain) (q δ : ℚ) (h : ℕ) (a : ℤ → ℕ) :
    let b := scalarCeilWidth q
    let T := scalarBudgetT δ
    scalarSampler d q δ h a =
      (Prob.iidList (scalarAttemptRoll (scalarIndexBits d b T) h) (scalarBudgetJ T)).map
        (fun us ↦ (firstAccepted (scalarAttemptBits d b T h a) d.mode us).2) := by
  dsimp only
  rw [scalarSampler, cappedRejection_eq_firstAccepted]

/-- Every path uses at most the stated number of attempts, including failed
index draws. The returned integer is legal and lies in the chosen window. -/
theorem scalarSampler_path (d : ScalarDomain) (q δ : ℚ) (h : ℕ) (a : ℤ → ℕ)
    (us : List (Fin (2 ^ scalarIndexBits d (scalarCeilWidth q) (scalarBudgetT δ)) × Fin (2 ^ h)))
    (hu : us.length ≤ scalarBudgetJ (scalarBudgetT δ)) :
    let b := scalarCeilWidth q
    let T := scalarBudgetT δ
    let r := firstAccepted (scalarAttemptBits d b T h a) d.mode us
    r.1 ≤ scalarBudgetJ T ∧ r.2 ∈ scalarWindow d b T := by
  dsimp only
  refine ⟨(firstAccepted_count_le _ _ _).trans hu, firstAccepted_mem _ _ _ ?_ ?_⟩
  · exact scalarMode_mem_window d (scalarCeilWidth_pos q) (scalarBudgetT_pos δ)
  · intro u _ k hk
    exact scalarAttemptBits_mem d _ _ h a u hk

/-- A conditional numerical specification for the finite sampler. Every legal
candidate coin is within absolute error `δ/(4J)` of its exact relative weight.
The theorem accounts for discarded Gaussian mass and the modal timeout. -/
theorem tvDist_scalarSampler_le (d : ScalarDomain) {q δ : ℚ} (hq : 0 < q) (hδ : 0 < δ)
    (h : ℕ) (a : ℤ → ℕ)
    (ha : ∀ k ∈ scalarWindow d (scalarCeilWidth q) (scalarBudgetT δ), a k ≤ 2 ^ h)
    (happrox : ∀ k ∈ scalarWindow d (scalarCeilWidth q) (scalarBudgetT δ),
      |(a k : ℝ) / ((2 ^ h : ℕ) : ℝ) - scalarRelativeWeight d q k| ≤
        (δ : ℝ) / (4 * (scalarBudgetJ (scalarBudgetT δ) : ℝ))) :
    Prob.tvDist (scalarSampler d q δ h a) (scalarIdeal d hq) ≤ (δ : ℝ) := by
  let b := scalarCeilWidth q
  let T := scalarBudgetT δ
  let J := scalarBudgetJ T
  let A := idealScalarAttempt d hq b T
  have hb : 0 < b := scalarCeilWidth_pos q
  have hT : 0 < T := scalarBudgetT_pos δ
  have hJ : 0 < J := scalarBudgetJ_pos hT
  have hδ' : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  obtain ⟨hwide, hsmall⟩ := scalarCeilWidth_bounds hq
  let P := (scalarAttemptRoll (scalarIndexBits d b T) h).map (scalarAttemptBits d b T h a)
  have hAttempt : Prob.tvDist P A ≤ (δ : ℝ) / (4 * (J : ℝ)) := by
    dsimp only [P, A]
    rw [scalarAttemptRoll_map d b T h a ha, idealScalarAttempt_eq]
    exact tvDist_scalarAttempt_le d b T _ _ _ _ (by positivity) happrox
  have hApprox : Prob.tvDist (scalarSampler d q δ h a) (cappedRejection A d.mode J) ≤ (δ : ℝ) / 4 := by
    rw [scalarSampler]
    change Prob.tvDist (cappedRejection P d.mode J) (cappedRejection A d.mode J) ≤ _
    refine (tvDist_cappedRejection_le _ _ _ _).trans ?_
    calc
      _ ≤ (J : ℝ) * ((δ : ℝ) / (4 * (J : ℝ))) :=
        mul_le_mul_of_nonneg_left hAttempt hJ'.le
      _ = _ := by field_simp
  have hTimeout :
      Prob.tvDist (cappedRejection A d.mode J) (scalarTruncated d hq hb hT) ≤ (δ : ℝ) / 4 :=
    (tvDist_cappedRejection_target_le A d.mode _ (idealScalarAttempt_conditional d hq hb hT) J).trans
      ((idealScalarAttempt_timeout_le d hq hb hT hsmall).trans (scalarBudgetT_tail hδ))
  have hTail : Prob.tvDist (scalarTruncated d hq hb hT) (scalarIdeal d hq) ≤ (δ : ℝ) / 4 :=
    (tvDist_scalarTruncated_le d hq hb hT).trans
      ((scalarTail_relative_le d hq hb hT hwide hsmall).trans (scalarBudgetT_tail hδ))
  refine (Prob.tvDist_triangle _ (cappedRejection A d.mode J) _).trans ?_
  linarith [Prob.tvDist_triangle (cappedRejection A d.mode J) (scalarTruncated d hq hb hT)
    (scalarIdeal d hq)]

/-- For large exact squared-distance differences the numerator is zero. On
the bounded input range, the supplied routine rounds the exponential. -/
def scalarCutoffNumerator (d : ScalarDomain) (q : ℚ) (h : ℕ) (roundExp : ℚ → ℕ) (k : ℤ) : ℕ :=
  let X := scalarRelativeExponent d q k
  if (h : ℚ) ≤ X then 0 else roundExp X

theorem scalarRelativeWeight_cutoff (d : ScalarDomain) (q : ℚ) (k : ℤ) {h : ℕ}
    (hx : (h : ℚ) ≤ scalarRelativeExponent d q k) :
    scalarRelativeWeight d q k ≤ (1 / 2 : ℝ) ^ h := by
  have hx' : (h : ℝ) ≤ (scalarRelativeExponent d q k : ℝ) := by exact_mod_cast hx
  have hpi : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
  have hl : (h : ℝ) ≤ π * (scalarRelativeExponent d q k : ℝ) := calc
    _ ≤ (scalarRelativeExponent d q k : ℝ) := hx'
    _ ≤ _ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hpi ((Nat.cast_nonneg h).trans hx')
  rw [scalarRelativeWeight_eq]
  exact (Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_nat_le_half_pow h)

/-- Executable cutoff plus bounded-range dyadic rounding suffices for the
same TV guarantee. The only numerical premise is the bounded-range coin's
absolute rounding error and numerator range. -/
theorem tvDist_scalarSampler_cutoff_le (d : ScalarDomain) {q δ : ℚ} (hq : 0 < q) (hδ : 0 < δ)
    (roundExp : ℚ → ℕ)
    (hround : ∀ x : ℚ, 0 ≤ x → x < (scalarBudgetCoinBits δ : ℚ) →
      roundExp x ≤ 2 ^ scalarBudgetCoinBits δ ∧
      |(roundExp x : ℝ) / ((2 ^ scalarBudgetCoinBits δ : ℕ) : ℝ) -
          Real.exp (-π * (x : ℝ))| ≤ (δ : ℝ) / (4 * (scalarBudgetJ (scalarBudgetT δ) : ℝ))) :
    Prob.tvDist
      (scalarSampler d q δ (scalarBudgetCoinBits δ) (scalarCutoffNumerator d q (scalarBudgetCoinBits δ) roundExp))
      (scalarIdeal d hq) ≤ (δ : ℝ) := by
  let h := scalarBudgetCoinBits δ
  have hpt (k : ℤ) (hk : k ∈ scalarWindow d (scalarCeilWidth q) (scalarBudgetT δ)) :
      scalarCutoffNumerator d q h roundExp k ≤ 2 ^ h ∧
      |(scalarCutoffNumerator d q h roundExp k : ℝ) / ((2 ^ h : ℕ) : ℝ) - scalarRelativeWeight d q k| ≤
        (δ : ℝ) / (4 * (scalarBudgetJ (scalarBudgetT δ) : ℝ)) := by
    have hx₀ := scalarRelativeExponent_nonneg d hq ((mem_scalarWindow_iff d _ _ k).mp hk).1
    by_cases hx : (h : ℚ) ≤ scalarRelativeExponent d q k
    · simp only [scalarCutoffNumerator, hx, ite_true, Nat.zero_le, Nat.cast_zero, zero_div, zero_sub,
        abs_neg, abs_of_pos (scalarRelativeWeight_pos d q k), true_and]
      exact (scalarRelativeWeight_cutoff d q k hx).trans (scalarBudgetCoinBits_error hδ)
    · simpa only [scalarCutoffNumerator, hx, ite_false, scalarRelativeWeight_eq] using
        hround (scalarRelativeExponent d q k) hx₀ (lt_of_not_ge hx)
  exact tvDist_scalarSampler_le d hq hδ h _ (fun k hk ↦ (hpt k hk).1) (fun k hk ↦ (hpt k hk).2)

end GDD.Sampling
