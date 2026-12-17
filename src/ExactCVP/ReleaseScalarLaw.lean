import ExactCVP.ReleaseScalarPlan

/-! # Exact finite-tape pushforward and Gaussian approximation -/

namespace CVPRelease.Scalar

open GDD.Sampling G2.CVPBridge

/-- The unconditional law. This equality also holds outside the analytic
parameter range. The modal fallback is included in the PMF. -/
theorem program_law (d : ScalarDomain) (q δ : ℚ) :
    let h := scalarBudgetCoinBits δ
    (Draw.uniform (Fin (tapeBits d q δ) → Bool)).map (program d q δ) =
      scalarSampler d q δ h (scalarCutoffNumerator d q h (roundedCoin h)) := by
  change (Draw.uniform (Tape (parameters d q δ).bits)).map (parameters d q δ).sample = _
  rw [parameters_eq]
  exact Params.scalar_law d q δ _ _

/-- Equivalently, generate the entire input with the supplied fair coin. -/
theorem fairBits_law (d : ScalarDomain) (q δ : ℚ) :
    let h := scalarBudgetCoinBits δ
    (Draw.fairBits (tapeBits d q δ)).map (program d q δ) =
      scalarSampler d q δ h (scalarCutoffNumerator d q h (roundedCoin h)) := by
  rw [Draw.fairBits_uniform]
  exact program_law d q δ

/-- The G2 TV guarantee on the actual deterministic tape reader. -/
theorem program_tv (d : ScalarDomain) {q δ : ℚ} (hq : 0 < q) (hδ : 0 < δ) :
    GDD.Prob.tvDist ((Draw.uniform (Tape (tapeBits d q δ))).map (program d q δ))
      (scalarIdeal d hq) ≤ (δ : ℝ) := by
  rw [program_law]
  exact G2.CVPBridge.scalar_tv d hq hδ

theorem fairBits_tv (d : ScalarDomain) {q δ : ℚ} (hq : 0 < q) (hδ : 0 < δ) :
    GDD.Prob.tvDist ((Draw.fairBits (tapeBits d q δ)).map (program d q δ))
      (scalarIdeal d hq) ≤ (δ : ℝ) := by
  rw [Draw.fairBits_uniform]
  exact program_tv d hq hδ

/-- For a shifted law, the width in `scalarPMF` is the square root of the input. -/
theorem shifted_tv (c : ℚ) {q δ : ℚ} (hq : 0 < q) (hδ : 0 < δ) :
    GDD.Prob.tvDist
      ((Draw.uniform (Tape (tapeBits (.shifted c) q δ))).map (program (.shifted c) q δ))
      (scalarPMF (Real.sqrt_pos.mpr (by exact_mod_cast hq : (0 : ℝ) < (q : ℝ))) (c : ℝ)) ≤
        (δ : ℝ) := by
  exact program_tv (.shifted c) hq hδ

theorem nonzero_tv {q δ : ℚ} (hq : 0 < q) (hδ : 0 < δ) :
    GDD.Prob.tvDist
      ((Draw.uniform (Tape (tapeBits .centeredNonzero q δ))).map
        (program .centeredNonzero q δ))
      (nonzeroScalarPMF (Real.sqrt_pos.mpr (by exact_mod_cast hq : (0 : ℝ) < (q : ℝ)))) ≤
        (δ : ℝ) := by
  exact program_tv .centeredNonzero hq hδ

/-- Joint law of the stopping count and integer, before projecting to the sampler.
The list includes all reserved rolls, even on paths that stop early. -/
theorem run_law (d : ScalarDomain) (q δ : ℚ) :
    let b := scalarCeilWidth q
    let T := scalarBudgetT δ
    let h := scalarBudgetCoinBits δ
    let a := scalarCutoffNumerator d q h (roundedCoin h)
    (Draw.uniform (Tape (tapeBits d q δ))).map (run d q δ) =
      (GDD.Prob.iidList (scalarAttemptRoll (scalarIndexBits d b T) h) (scalarBudgetJ T)).map
        (firstAccepted (scalarAttemptBits d b T h a) d.mode) := by
  change (Draw.uniform (Tape (parameters d q δ).bits)).map (parameters d q δ).run = _
  rw [parameters_eq, Params.run_law]
  rfl

end CVPRelease.Scalar
