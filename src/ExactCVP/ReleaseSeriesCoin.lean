import ExactCVP.ReleaseEstimate
import ExactCVP.ReleaseExpansion
import ExactCVP.ReleaseAtan
import GDD.Sampling.ScalarSampler

/-!
# Exponential coin using unreduced integer polynomials

No irrational quantity enters the exponent comparison, the loops, or
the final rounding. The choice of a new integer approximation is covered
by an absolute-error theorem, without claiming identity with the log grid.
-/
namespace CVPRelease.Series
open GDD.Sampling

theorem active {x y : ℤ} {h : ℕ} (hx : 0 ≤ x) (hy : 0 < y) (lt : x < Int.ofNat h * y) :
    coin h x y ≤ 2^h ∧
    |(coin h x y : ℝ)/2^h - Real.exp (-Real.pi*((x:ℝ)/y))| ≤ (1/2:ℝ)^h := by
  let P := (piRatio (precision h)).1
  let Q := (piRatio (precision h)).2
  have cert : AtanProof.PiRatioSpec (precision h) P Q := AtanProof.piRatio_spec _
  have hp := cert.num_pos
  have hq := cert.den_pos
  have u : 0 ≤ x*P := by positivity
  have v : 0 < y*Q := by positivity
  have hdiv : 0 ≤ (x:ℝ)/y := by positivity
  have small : (x:ℝ)/y ≤ h := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast lt.le
  have acc := Expansion.partialSum_invariant u v (terms h)
  obtain ⟨_,bound,error⟩ := Expansion.round_spec h acc.den_pos acc.den_le_num
  rw [coin, ite_eq_right (not_le.mpr lt)]
  refine ⟨bound, Taylor.combine cert.bounds.1 cert.bounds.2 ?_ hdiv small ?_⟩
  · exact le_trans (le_abs_self _) ((abs_sub_comm _ _).trans_le cert.error)
  · have eq : ((P:ℝ)/Q)*((x:ℝ)/y) = ((x*P:ℤ):ℝ)/(↑(y*Q:ℤ):ℝ) := by
      rw [div_mul_div_comm, Int.cast_mul, Int.cast_mul, mul_comm (P:ℝ), mul_comm (Q:ℝ)]
    rw [eq, Taylor.sum]
    simp only [Taylor.term, ← acc.value, inv_div]
    exact error

theorem coin_spec (h : ℕ) {x y : ℤ} (hx : 0 ≤ x) (hy : 0 < y) :
    coin h x y ≤ 2^h ∧
    |(coin h x y : ℝ)/2^h - Real.exp (-Real.pi*((x:ℝ)/y))| ≤ (1/2:ℝ)^h := by
  rcases lt_or_ge x (Int.ofNat h * y) with lt | ge
  · exact active hx hy lt
  · have high : (h:ℝ) ≤ (x:ℝ)/y := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast ge
    have ht : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    have he := high.trans (le_mul_of_one_le_left ((Nat.cast_nonneg h).trans high) ht)
    rw [coin,ite_eq_left ge]
    refine ⟨Nat.zero_le _, ?_⟩
    rw [Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_pos (Real.exp_pos _), neg_mul]
    exact (Real.exp_le_exp.mpr (neg_le_neg he)).trans (exp_neg_nat_le_half_pow h)

def rational (h : ℕ) (x : ℚ) : ℕ := coin h x.num x.den

theorem rational_spec (h : ℕ) {x : ℚ} (hx : 0 ≤ x) :
    rational h x ≤ 2^h ∧
    |(rational h x : ℝ)/2^h - Real.exp (-Real.pi*(x:ℝ))| ≤ (1/2:ℝ)^h := by
  have pos : 0 ≤ x.num := Rat.num_nonneg.mpr hx
  have hc := coin_spec h pos (by exact_mod_cast x.den_pos : (0:ℤ) < x.den)
  rw [Int.cast_natCast, ← Rat.cast_def] at hc
  exact hc

theorem scalar_tv (d : ScalarDomain) {q δ : ℚ} (hq : 0 < q) (hδ : 0 < δ) :
    let h := scalarBudgetCoinBits δ
    GDD.Prob.tvDist (scalarSampler d q δ h (scalarCutoffNumerator d q h (rational h)))
      (scalarIdeal d hq) ≤ (δ:ℝ) := by
  apply tvDist_scalarSampler_cutoff_le d hq hδ
  intro x hx _
  obtain ⟨range,close⟩ := rational_spec (scalarBudgetCoinBits δ) hx
  refine ⟨range, ?_⟩
  push_cast
  exact close.trans (scalarBudgetCoinBits_error hδ)

end CVPRelease.Series
