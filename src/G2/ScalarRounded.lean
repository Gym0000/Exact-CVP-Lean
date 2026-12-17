module

public import GDD.Alg.Exact.NumericExpGrid
public import GDD.Sampling.ScalarSampler
public import G2.CoinRounding

/-! A concrete dyadic numerator for both scalar domains, using G1's bisection
and Machin approximation. This instantiates a kernel, not a RAM execution. -/
@[expose] public section
namespace G2.CVPBridge
open GDD.Alg.Exact.Numeric GDD.Sampling GDD.Coins
open scoped Real

def gridCoin (a : ℕ) (x : ℚ) : ℕ := (gridIndex (scaleA (-x) piA) a).toNat

theorem gridCoin_spec (a : ℕ) {x : ℚ} (hx : 0 ≤ x) :
    gridCoin a x ≤ 2 ^ (a+1) ∧
    |(gridCoin a x : ℝ) / ((2 ^ (a+1) : ℕ) : ℝ) - Real.exp (-π * (x : ℝ))| ≤
      (1/2 : ℝ)^a := by
  let f := scaleA (-x) piA
  obtain ⟨lo,hi⟩ := gridIndex_range f a
  have idn : (gridCoin a x : ℤ) = gridIndex f a := Int.toNat_of_nonneg lo
  constructor
  · rw [← idn] at hi
    exact_mod_cast hi
  have ha : Approximates f (-π * (x : ℝ)) :=
    (scaleA_ok (-x) piA_ok).congr_target (by push_cast; ring)
  have h := expGrid_accuracy ha a
  have neg : -π * (x : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr Real.pi_pos.le) (by exact_mod_cast hx)
  change |(expGrid f a : ℝ) - _| ≤ _ at h
  rw [expGrid,gridWord,← idn,capExp,min_eq_left neg] at h
  simpa [dyadicStep,one_div,inv_pow] using h

/-- The public bit budget is sufficient. The proof never unfolds its private formula. -/
def roundedCoin (h : ℕ) (x : ℚ) : ℕ := (gridCoin (h+1) x + 2)/4

theorem roundedCoin_spec (h : ℕ) {x : ℚ} (hx : 0 ≤ x) :
    roundedCoin h x ≤ 2^h ∧
    |(roundedCoin h x : ℝ) / ((2^h : ℕ) : ℝ) - Real.exp (-π * (x : ℝ))| ≤ (1/2 : ℝ)^h :=
  G2.CoinRounding.round_dyadic h _ _ (gridCoin_spec (h+1) hx).1 (gridCoin_spec (h+1) hx).2

theorem scalar_tv (d : ScalarDomain) {q δ : ℚ} (hq : 0 < q) (hδ : 0 < δ) :
    GDD.Prob.tvDist
      (scalarSampler d q δ (scalarBudgetCoinBits δ)
        (scalarCutoffNumerator d q (scalarBudgetCoinBits δ) (roundedCoin (scalarBudgetCoinBits δ))))
      (scalarIdeal d hq) ≤ (δ : ℝ) := by
  apply tvDist_scalarSampler_cutoff_le d hq hδ
  intro x hx _
  obtain ⟨le, err⟩ := roundedCoin_spec (scalarBudgetCoinBits δ) hx
  exact ⟨le,err.trans (scalarBudgetCoinBits_error hδ)⟩

end G2.CVPBridge
