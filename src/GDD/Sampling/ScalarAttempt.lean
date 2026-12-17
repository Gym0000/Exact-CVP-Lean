module

public import GDD.Sampling.Coin
public import GDD.Sampling.ScalarWindow
import GDD.Prob.Kernel

/-! # Index-bit rejection and dyadic Bernoulli coins for a scalar attempt -/

public section

noncomputable section

open scoped ENNReal

namespace GDD.Sampling

/-- Uniform randomness represented by the integer encoded by `b` fair bits. -/
def uniformBits (b : ℕ) : PMF (Fin (2 ^ b)) :=
  PMF.ofFintype (fun _ ↦ ((2 ^ b : ℕ) : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    exact ENNReal.inv_mul_cancel (by positivity : ((2 ^ b : ℕ) : ℝ≥0∞) ≠ 0)
      (ENNReal.natCast_ne_top _))

theorem uniformBits_apply (b : ℕ) (i : Fin (2 ^ b)) :
    uniformBits b i = ((2 ^ b : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [uniformBits, PMF.ofFintype_apply]

theorem uniformBits_apply_toReal (b : ℕ) (i : Fin (2 ^ b)) :
    (uniformBits b i).toReal = ((2 ^ b : ℕ) : ℝ)⁻¹ := by
  rw [uniformBits_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Number of index bits in one attempt. Excess bit patterns are rejected. -/
def scalarIndexBits (d : ScalarDomain) (b T : ℕ) : ℕ :=
  Nat.clog 2 (scalarWindowCount d b T)

theorem scalarWindowCount_le_pow_indexBits (d : ScalarDomain) (b T : ℕ) :
    scalarWindowCount d b T ≤ 2 ^ scalarIndexBits d b T := by
  unfold scalarIndexBits
  exact Nat.le_pow_clog (by decide) _

theorem pow_indexBits_le_twice_count (d : ScalarDomain) (b T : ℕ)
    (hn : 0 < scalarWindowCount d b T) :
    2 ^ scalarIndexBits d b T ≤ 2 * scalarWindowCount d b T := by
  unfold scalarIndexBits
  let m := scalarWindowCount d b T
  change 0 < m at hn
  change 2 ^ Nat.clog 2 m ≤ 2 * m
  cases he : Nat.clog 2 m with
  | zero => simp only [pow_zero]; omega
  | succ j =>
    have hm : 1 < m := by
      by_contra! h
      have hzero := Nat.clog_of_right_le_one h 2
      omega
    have hpow := Nat.pow_pred_clog_lt_self 2 hm
    rw [he, Nat.pred_succ] at hpow
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ hpow.le

/-- Postprocess the index draw using the supplied acceptance probability. -/
def scalarAttemptStep (d : ScalarDomain) (b T : ℕ) (a : ℤ → ℝ)
    (ha : ∀ k ∈ scalarWindow d b T, 0 ≤ a k ∧ a k ≤ 1) (i : Fin (2 ^ scalarIndexBits d b T)) :
    PMF (Option ℤ) :=
  if hi : i.val < scalarWindowCount d b T then
    let k := scalarWindowValue d b T i.val
    let hk := scalarWindowValue_mem hi
    (coin (a k) (ha k hk).1 (ha k hk).2).map (fun c : Bool ↦ if c then some k else none)
  else PMF.pure none

/-- One rejection attempt with an index drawn using `scalarIndexBits` bits. -/
def scalarAttempt (d : ScalarDomain) (b T : ℕ) (a : ℤ → ℝ)
    (ha : ∀ k ∈ scalarWindow d b T, 0 ≤ a k ∧ a k ≤ 1) : PMF (Option ℤ) :=
  (uniformBits (scalarIndexBits d b T)).bind (scalarAttemptStep d b T a ha)

private theorem scalarAttemptStep_some (d : ScalarDomain) (b T : ℕ) (a : ℤ → ℝ)
    (ha : ∀ k ∈ scalarWindow d b T, 0 ≤ a k ∧ a k ≤ 1) (i : Fin (2 ^ scalarIndexBits d b T)) (k : ℤ) :
    (scalarAttemptStep d b T a ha i (some k)).toReal =
      if i.val < scalarWindowCount d b T ∧ k = scalarWindowValue d b T i.val then a k else 0 := by
  by_cases hi : i.val < scalarWindowCount d b T
  · rw [scalarAttemptStep, dite_eq_left hi, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    have h₀ : 0 ≤ a (scalarWindowValue d b T i.val) := (ha _ (scalarWindowValue_mem hi)).1
    by_cases he : k = scalarWindowValue d b T i.val <;>
      simp [hi, he, coin_apply, ENNReal.toReal_ofReal h₀]
  · simp [scalarAttemptStep, hi, PMF.pure_apply]

theorem scalarAttempt_some (d : ScalarDomain) (b T : ℕ) (a : ℤ → ℝ)
    (ha : ∀ k ∈ scalarWindow d b T, 0 ≤ a k ∧ a k ≤ 1) (k : ℤ) :
    (scalarAttempt d b T a ha (some k)).toReal =
      (scalarWindow d b T).indicator a k / ((2 ^ scalarIndexBits d b T : ℕ) : ℝ) := by
  classical
  rw [scalarAttempt, Prob.bind_apply_toReal]
  simp_rw [uniformBits_apply_toReal, scalarAttemptStep_some]
  by_cases hk : k ∈ scalarWindow d b T
  · let i : Fin (2 ^ scalarIndexBits d b T) :=
      ⟨scalarWindowIndex d b T k, (scalarWindowIndex_lt hk).trans_le
        (scalarWindowCount_le_pow_indexBits d b T)⟩
    rw [Set.indicator_of_mem hk, tsum_eq_single i]
    · have hki : scalarWindowValue d b T i.val = k := scalarWindowValue_index hk
      simp only [scalarWindowIndex_lt hk, hki, and_true, ite_true, i]
      ring
    · intro j hj
      have hne : k ≠ scalarWindowValue d b T j.val := by
        intro he
        apply hj
        apply Fin.ext
        change j.val = scalarWindowIndex d b T k
        rw [he, scalarWindowIndex_value]
      simp [hne]
  · have hno (i : Fin (2 ^ scalarIndexBits d b T)) :
        ¬(i.val < scalarWindowCount d b T ∧ k = scalarWindowValue d b T i.val) := by
      rintro ⟨hi, rfl⟩
      exact hk (scalarWindowValue_mem hi)
    simp [Set.indicator_of_notMem hk, hno]

/-- Changing valid index coins by at most `ε` changes the whole attempt by at most `ε`. -/
theorem tvDist_scalarAttempt_le (d : ScalarDomain) (b T : ℕ) (a a' : ℤ → ℝ)
    (ha : ∀ k ∈ scalarWindow d b T, 0 ≤ a k ∧ a k ≤ 1)
    (ha' : ∀ k ∈ scalarWindow d b T, 0 ≤ a' k ∧ a' k ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ k ∈ scalarWindow d b T, |a k - a' k| ≤ ε) :
    Prob.tvDist (scalarAttempt d b T a ha) (scalarAttempt d b T a' ha') ≤ ε := by
  rw [scalarAttempt, scalarAttempt]
  apply Prob.tvDist_bind_le_of_support
  intro i _
  by_cases hi : i.val < scalarWindowCount d b T
  · rw [scalarAttemptStep, scalarAttemptStep, dite_eq_left hi, dite_eq_left hi]
    let k := scalarWindowValue d b T i.val
    have hk : k ∈ scalarWindow d b T := scalarWindowValue_mem hi
    exact (Prob.tvDist_map_le _ _ _).trans ((tvDist_coin (ha k hk).1 (ha k hk).2
      (ha' k hk).1 (ha' k hk).2).trans_le (h k hk))
  · simpa [scalarAttemptStep, hi] using hε

/-- An exact Bernoulli draw using an `h`-bit integer and a dyadic numerator. -/
def dyadicCoin (h a : ℕ) : PMF Bool :=
  (uniformBits h).map (fun u ↦ decide (u.val < a))

private theorem dyadicCoin_true (h a : ℕ) (ha : a ≤ 2 ^ h) :
    (dyadicCoin h a true).toReal = (a : ℝ) / ((2 ^ h : ℕ) : ℝ) := by
  rw [dyadicCoin, PMF.map_apply, tsum_fintype]
  have hpred (u : Fin (2 ^ h)) : (true = decide (u.val < a)) ↔ u.val < a := by
    simp
  simp_rw [hpred, uniformBits_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun j ↦ if j < a then ((2 ^ h : ℕ) : ℝ≥0∞)⁻¹ else 0), ← Finset.sum_filter]
  have hrange : (Finset.range (2 ^ h)).filter (fun j ↦ j < a) = Finset.range a := by
    ext j
    simp
    omega
  rw [hrange, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  rfl

theorem dyadicProbability_mem (h a : ℕ) (ha : a ≤ 2 ^ h) :
    0 ≤ (a : ℝ) / ((2 ^ h : ℕ) : ℝ) ∧ (a : ℝ) / ((2 ^ h : ℕ) : ℝ) ≤ 1 := by
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast ha)⟩

theorem dyadicCoin_eq_coin (h a : ℕ) (ha : a ≤ 2 ^ h) :
    dyadicCoin h a = coin ((a : ℝ) / ((2 ^ h : ℕ) : ℝ))
      (dyadicProbability_mem h a ha).1 (dyadicProbability_mem h a ha).2 := by
  ext c
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  have hsum := Prob.tsum_mass (dyadicCoin h a)
  rw [tsum_fintype, Fintype.sum_bool, dyadicCoin_true h a ha] at hsum
  rw [coin_apply]
  cases c
  · simp only [Bool.false_eq_true, ite_false,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (dyadicProbability_mem h a ha).2)]
    linarith
  · simpa only [ite_true, ENNReal.toReal_ofReal (dyadicProbability_mem h a ha).1] using dyadicCoin_true h a ha

/-- A pair of independent bit blocks. A realization may leave the second
block unread when the index is out of range. -/
def scalarAttemptRoll (indexBits h : ℕ) : PMF (Fin (2 ^ indexBits) × Fin (2 ^ h)) :=
  (uniformBits indexBits).bind (fun i ↦ (uniformBits h).map (Prod.mk i))

/-- One executable attempt. Decode a valid index and compare the coin bits
to the supplied numerator for that candidate. -/
def scalarAttemptBits (d : ScalarDomain) (b T h : ℕ) (a : ℤ → ℕ)
    (u : Fin (2 ^ scalarIndexBits d b T) × Fin (2 ^ h)) : Option ℤ :=
  if u.1.val < scalarWindowCount d b T then
    let k := scalarWindowValue d b T u.1.val
    if u.2.val < a k then some k else none
  else none

theorem scalarAttemptBits_mem (d : ScalarDomain) (b T h : ℕ) (a : ℤ → ℕ)
    (u : Fin (2 ^ scalarIndexBits d b T) × Fin (2 ^ h)) {k : ℤ}
    (hk : scalarAttemptBits d b T h a u = some k) : k ∈ scalarWindow d b T := by
  unfold scalarAttemptBits at hk
  split at hk
  · rename_i hi
    dsimp only at hk
    split at hk
    · cases hk
      exact scalarWindowValue_mem hi
    · contradiction
  · contradiction

theorem scalarAttemptRoll_map (d : ScalarDomain) (b T h : ℕ) (a : ℤ → ℕ)
    (ha : ∀ k ∈ scalarWindow d b T, a k ≤ 2 ^ h) :
    (scalarAttemptRoll (scalarIndexBits d b T) h).map (scalarAttemptBits d b T h a) =
      scalarAttempt d b T (fun k ↦ (a k : ℝ) / ((2 ^ h : ℕ) : ℝ))
        (fun k hk ↦ dyadicProbability_mem h (a k) (ha k hk)) := by
  rw [scalarAttemptRoll, PMF.map_bind, scalarAttempt]
  congr 1
  funext i
  rw [PMF.map_comp, scalarAttemptStep]
  by_cases hi : i.val < scalarWindowCount d b T
  · rw [dite_eq_left hi]
    let k := scalarWindowValue d b T i.val
    have hk : k ∈ scalarWindow d b T := scalarWindowValue_mem hi
    change _ = (coin ((a k : ℝ) / ((2 ^ h : ℕ) : ℝ))
      (dyadicProbability_mem h (a k) (ha k hk)).1 (dyadicProbability_mem h (a k) (ha k hk)).2).map
        (fun c : Bool ↦ if c then some k else none)
    rw [← dyadicCoin_eq_coin h (a k) (ha k hk), dyadicCoin, PMF.map_comp]
    congr 1
    funext u
    dsimp only [Function.comp_def]
    simp [scalarAttemptBits, hi, k]
  · rw [dite_eq_right hi]
    have he : scalarAttemptBits d b T h a ∘ Prod.mk i = Function.const _ (none : Option ℤ) :=
      funext (fun u ↦ by simp [scalarAttemptBits, hi])
    rw [he, PMF.map_const]

end GDD.Sampling
