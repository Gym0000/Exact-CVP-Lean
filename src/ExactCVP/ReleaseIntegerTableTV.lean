import ExactCVP.ReleaseIntegerTableStatus

/-!
# Categorical error for the integer series implementation

The real comparison law uses the original scores. Centering at the observed
minimum cancels in normalization. The actual sampler keeps the deterministic
fallback and pays its exact probability separately.
-/

namespace CVPRelease.IntegerTable

open Suffix (lookup total target actual fallbackProb)
open GDD.Prob Finset
open scoped Real

variable {N a : ℕ} {P : Type*} (v : Fin N → ℚ) (hN : 0 < N) (Q : ℚ) (hQ : 0 < Q)

include hQ

section Precision

variable (b r : ℕ) (fallback : Fin N) (f : Fin N → P)

/-- Centered normalization incurs at most one scaled unit per row.
There is no lower bound on precision or requirement of distinct payloads. -/
theorem integer_error (E : Set P) :
    |Weights.law (fun i => lookup (build v hN Q b) i) f E -
      eventProb (target v hN Q f) E| ≤ N * (1 / 2 ^ b) := by
  let t := build v hN Q b
  have hp : 0 < ∑ i, (lookup t i : ℝ) := by
    have ht : 0 < ∑ i, lookup t i := (Suffix.total_eq_sum t) ▸ total_pos v hN Q b hQ
    exact_mod_cast ht
  have hscaled : 0 < ∑ i, (lookup t i : ℝ) / 2 ^ b := by
    rw [← sum_div]
    exact div_pos hp (by positivity)
  rw [Suffix.target_shifted, Weights.law, Weights.law, ← Weights.weighted_scale _ b]
  exact Weights.weighted_error (fun i => by positivity) hscaled
    (Weights.shiftedGaussian_mass hN _ _) (lookup_error v hN Q b hQ)
    (fun i => Weights.hit_mem E (f i))

theorem tvDist_actual_sharp :
    tvDist (actual (build v hN Q b) fallback f r) (target v hN Q f) ≤
      fallbackProb (build v hN Q b) r + N * (1 / 2 ^ b) := by
  refine (tvDist_le_iff_eventProb_sub_le ..).mpr fun E => ?_
  refine (le_abs_self _).trans ((abs_sub_le _
    (Weights.law (fun i => lookup (build v hN Q b) i) f E) _).trans ?_)
  exact add_le_add (Suffix.actual_error _ fallback f r (total_pos v hN Q b hQ) E)
    (integer_error v hN Q hQ b f E)

theorem tvDist_actual_le :
    tvDist (actual (build v hN Q b) fallback f r) (target v hN Q f) ≤
      1 / 2 ^ r + N * (1 / 2 ^ b) :=
  (tvDist_actual_sharp v hN Q hQ b r fallback f).trans
    (add_le_add (Suffix.fallbackProb_le _ r (total_pos v hN Q b hQ)) le_rfl)

end Precision

/-- The requested precision and attempt schedule leaves slack even at p = 0. -/
theorem tvDist_actual_budget (ha : N ≤ 2 ^ a) (p : ℕ) (fallback : Fin N) (f : Fin N → P) :
    tvDist (actual (build v hN Q (a + p + 3)) fallback f (p + 2)) (target v hN Q f) ≤
      1 / 2 ^ p := by
  refine (tvDist_actual_le v hN Q hQ _ _ fallback f).trans (le_trans ?_ (Suffix.budget ha p))
  gcongr
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)

theorem categorical (ha : N ≤ 2 ^ a) (p : ℕ) (fallback : Fin N) (f : Fin N → P) :
    let b := a + p + 3
    let t := build v hN Q b
    (∀ i, lookup t i = Series.coin b (exponentNum (v i) (Suffix.minimum v hN) Q)
      (exponentDen (v i) (Suffix.minimum v hN) Q)) ∧
    Suffix.Resources t a p ∧
    fallbackProb t (p + 2) = Weights.reject (total t) ^ (p + 2) ∧
    tvDist (actual t fallback f (p + 2)) (target v hN Q f) ≤ 1 / 2 ^ p :=
  ⟨lookup_coin v hN Q _ (by omega), build_resources v hN Q hQ ha p,
    Suffix.fallbackProb_eq _ _ (total_pos v hN Q _ hQ),
    tvDist_actual_budget v hN Q hQ ha p fallback f⟩

/-- Reuse the array across independent draws without rerunning the coin. -/
theorem tvDist_drawMany_le (ha : N ≤ 2 ^ a) (p : ℕ) (fallback : Fin N) (f : Fin N → P)
    (T : ℕ) :
    let t := build v hN Q (a + p + 3)
    tvDist ((iidList (Suffix.fairTape t (p + 2)) T).map (Suffix.drawMany t fallback f))
      (iidList (target v hN Q f) T) ≤ T * (1 / 2 ^ p) := by
  dsimp only
  rw [Suffix.drawMany_law]
  exact (tvDist_iidList_le _ _ T).trans (mul_le_mul_of_nonneg_left
    (tvDist_actual_budget v hN Q hQ ha p fallback f) (Nat.cast_nonneg _))

#print axioms integer_error
#print axioms tvDist_actual_sharp
#print axioms tvDist_actual_le
#print axioms tvDist_actual_budget
#print axioms categorical
#print axioms tvDist_drawMany_le

end CVPRelease.IntegerTable
