import ExactCVP.ReleaseSuffixLaw

/-!
# Total variation without a precision side condition

A minimum always contributes a full unit of scaled integer mass. This
allows the centered-test normalization estimate even for a coarse grid.
-/

noncomputable section

namespace CVPRelease.Suffix

open Finset GDD.Prob
open scoped Real

variable {N a : ℕ} {P : Type*}

section Error

variable (v : Fin N → ℚ) (hN : 0 < N) (q : ℚ) (hq : 0 < q)
  (b r : ℕ) (fallback : Fin N) (f : Fin N → P)

include hq

/-- An arbitrary decoded event, compared before bounded rejection. The
denominator in the centered estimate is the shifted real mass, at least one. -/
theorem integer_error (E : Set P) :
    |Weights.law (fun i => lookup (build v hN q b) i) f E -
      eventProb (target v hN q f) E| ≤ N * (1 / 2 ^ b) := by
  let t := build v hN q b
  have hp : 0 < ∑ i, (lookup t i : ℝ) := by
    have ht : 0 < ∑ i, lookup t i := (total_eq_sum t) ▸ total_pos v hN q b
    exact_mod_cast ht
  have hscaled : 0 < ∑ i, (lookup t i : ℝ) / 2 ^ b := by
    rw [← sum_div]
    exact div_pos hp (by positivity)
  rw [target_shifted, Weights.law, Weights.law, ← Weights.weighted_scale _ b]
  exact Weights.weighted_error (fun i => by positivity) hscaled
    (Weights.shiftedGaussian_mass hN _ _) (lookup_error v hN q b hq)
    (fun i => Weights.hit_mem E (f i))

/-- Keep the exact exhaustion probability and the sharper coefficient one. -/
theorem tvDist_actual_sharp :
    tvDist (actual (build v hN q b) fallback f r) (target v hN q f) ≤
      fallbackProb (build v hN q b) r + N * (1 / 2 ^ b) := by
  refine (tvDist_le_iff_eventProb_sub_le ..).mpr fun E => ?_
  refine (le_abs_self _).trans ((abs_sub_le _
    (Weights.law (fun i => lookup (build v hN q b) i) f E) _).trans ?_)
  exact add_le_add (actual_error _ fallback f r (total_pos v hN q b) E)
    (integer_error v hN q hq b f E)

/-- The requested TV guarantee for the actual pushforward of the uniform
bit tape. Neither the precision nor the attempt count needs to be positive. -/
theorem tvDist_actual_le :
    tvDist (actual (build v hN q b) fallback f r) (target v hN q f) ≤
      1 / 2 ^ r + 2 * N * (1 / 2 ^ b) := by
  refine (tvDist_actual_sharp v hN q hq b r fallback f).trans (add_le_add
    (fallbackProb_le _ r (total_pos v hN q b)) ?_)
  exact mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg (α := ℝ) N)])
    (by positivity)

end Error

/-- At the specified settings even the bound with coefficient two spends
only one half of the available error budget. -/
theorem budget_half (ha : N ≤ 2 ^ a) (p : ℕ) :
    1 / (2 : ℝ) ^ (p + 2) + 2 * N * (1 / 2 ^ (a + p + 3)) ≤ 1 / 2 ^ (p + 1) := by
  have h : (N : ℝ) ≤ 2 ^ a := by exact_mod_cast ha
  calc
    _ ≤ 1 / (2 : ℝ) ^ (p + 2) + 2 * 2 ^ a * (1 / 2 ^ (a + p + 3)) := by gcongr
    _ = _ := by
      simp only [pow_add]
      field_simp
      ring

theorem budget (ha : N ≤ 2 ^ a) (p : ℕ) :
    1 / (2 : ℝ) ^ (p + 2) + 2 * N * (1 / 2 ^ (a + p + 3)) ≤ 1 / 2 ^ p := by
  refine (budget_half ha p).trans ?_
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.le_succ p))

theorem tvDist_actual_budget (v : Fin N → ℚ) (hN : 0 < N) (q : ℚ) (hq : 0 < q)
    (ha : N ≤ 2 ^ a) (p : ℕ) (fallback : Fin N) (f : Fin N → P) :
    tvDist (actual (build v hN q (a + p + 3)) fallback f (p + 2)) (target v hN q f) ≤
      1 / 2 ^ p :=
  (tvDist_actual_le v hN q hq _ _ fallback f).trans (budget ha p)

/-- Bounds on stored numerators, total, ticket width, all the tape bits,
the number of complete tapes, and the actual fallback event. -/
structure Resources (t : Table N) (a p : ℕ) : Prop where
  entry_size : ∀ i, (lookup t i).size ≤ a + p + 4
  positive : 0 < total t
  total_range : 2 ^ (a + p + 3) ≤ total t ∧ total t ≤ 2 ^ (2 * a + p + 3)
  total_bits : a + p + 4 ≤ (total t).size ∧ (total t).size ≤ 2 * a + p + 4
  ticket_bits : a + p + 3 ≤ Nat.clog 2 (total t) ∧ Nat.clog 2 (total t) ≤ 2 * a + p + 3
  whole_tape : (p + 2) * (a + p + 3) ≤ tapeBits t (p + 2) ∧
    tapeBits t (p + 2) ≤ (p + 2) * (2 * a + p + 3)
  tape_count : Fintype.card (Tape t (p + 2)) ≤ 2 ^ ((p + 2) * (2 * a + p + 3))
  fallback : fallbackProb t (p + 2) ≤ 1 / 2 ^ (p + 2)

theorem build_resources (v : Fin N → ℚ) (hN : 0 < N) (q : ℚ) (ha : N ≤ 2 ^ a) (p : ℕ) :
    Resources (build v hN q (a + p + 3)) a p := by
  have he : a + (a + p + 3) = 2 * a + p + 3 := by omega
  have hu := total_le_pow v hN q (a + p + 3) ha
  have hs := total_size v hN q (a + p + 3) ha
  have hw := ticket_width v hN q (a + p + 3) ha
  have ht := tapeBits_bounds v hN q (a + p + 3) ha (p + 2)
  rw [he] at hu hs hw ht
  refine ⟨lookup_size v hN q _, total_pos v hN q _, ⟨(total_bounds v hN q _).1, hu⟩,
    hs, hw, ht, ?_, fallbackProb_le _ _ (total_pos v hN q _)⟩
  rw [tape_card]
  exact Nat.pow_le_pow_right (by decide) ht.2

/-- A single contract for the materialized table and all ways of decoding it. -/
theorem categorical (v : Fin N → ℚ) (hN : 0 < N) (q : ℚ) (hq : 0 < q)
    (ha : N ≤ 2 ^ a) (p : ℕ) (fallback : Fin N) (f : Fin N → P) :
    let b := a + p + 3
    let t := build v hN q b
    (∀ i, lookup t i = (Coin.cutoffRun b ((v i - minimum v hN) / q)).out) ∧
      Resources t a p ∧ tvDist (actual t fallback f (p + 2)) (target v hN q f) ≤ 1 / 2 ^ p :=
  ⟨lookup_cutoff v hN q _ (by omega), build_resources v hN q ha p,
    tvDist_actual_budget v hN q hq ha p fallback f⟩

end CVPRelease.Suffix
