/-
Discharges the obligation field `weakPrimeDensity : Nonempty Literature.WeakPrimeDensity`:
the interval `[Y, 2Y]` contains at least `c·Y / log Y` primes for all large `Y`.
The small-prime product estimate follows Mathlib.NumberTheory.Bertrand,
Copyright (c) 2020 Patrick Stevens, released under the Apache 2.0 license.
Authors of that source: Patrick Stevens, Bolton Bailey.
-/
module

public import Mathlib.NumberTheory.Bertrand
public import CvprLinfty.Literature.Primes

@[expose] public section


open Finset CvprLinfty.Literature

namespace CvprLinfty.Layered.Proofs.PrimeDensity

/-- Keep the factors above `n` in the standard Bertrand central binomial estimate. -/
theorem centralBinom_le_with_interval_primes (n : ℕ) (hn : 2 < n) :
    n.centralBinom ≤ (2 * n) ^ (Nat.sqrt (2 * n)) * 4 ^ (2 * n / 3) *
      (2 * n) ^ (primesInDyadicInterval n).card := by
  classical
  let s := (range (2 * n / 3 + 1)).filter Nat.Prime
  let f := fun p => p ^ n.centralBinom.factorization p
  have htop : ∀ p, f p ≤ 2 * n := fun p => Nat.pow_factorization_choose_le (by omega)
  have hlow : (∏ p ∈ s, f p) ≤ (2 * n) ^ (Nat.sqrt (2 * n)) * 4 ^ (2 * n / 3) := by
    rw [← Finset.prod_filter_mul_prod_filter_not s (· ≤ Nat.sqrt (2 * n))]
    apply Nat.mul_le_mul
    · refine (prod_le_prod (fun p _ => htop p)).trans ?_
      rw [prod_const]
      apply pow_right_mono₀ (by omega : 1 ≤ 2 * n)
      calc
        _ ≤ (Icc 1 (Nat.sqrt (2 * n))).card := card_le_card (fun p hp => by
          obtain ⟨hs, hle⟩ := mem_filter.mp hp
          exact mem_Icc.mpr ⟨(mem_filter.mp hs).2.one_lt.le, hle⟩)
        _ = _ := by simp
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      change _ ≤ ∏ p ∈ s, p
      refine (prod_le_prod (fun p hp => (?_ : f p ≤ p))).trans ?_
      · obtain ⟨hs, hh⟩ := mem_filter.mp hp
        have h := @Nat.factorization_choose_le_one p (2 * n) n (Nat.sqrt_lt'.mp (lt_of_not_ge hh))
        exact (pow_right_mono₀ (mem_filter.mp hs).2.one_lt.le h).trans (pow_one p).le
      · exact prod_le_prod_of_subset_of_one_le (filter_subset _ _)
          (fun p hp _ => (mem_filter.mp hp).2.one_lt.le)
  let big := ((range (2 * n + 1)).filter fun p => n < p ∧ Nat.Prime p)
  have sep : Disjoint s big := Finset.disjoint_left.mpr (by
    intro p h₁ h₂
    have h := mem_range.mp (mem_filter.mp h₁).1
    have h' := (mem_filter.mp h₂).2.1
    omega)
  have cover : s ∪ big ⊆ range (2 * n + 1) := by
    intro p hp
    rcases mem_union.mp hp with h | h
    · have h := mem_range.mp (mem_filter.mp h).1
      exact mem_range.mpr (by omega)
    · exact (mem_filter.mp h).1
  have eqn : n.centralBinom = ∏ p ∈ s ∪ big, f p := by
    rw [← n.prod_pow_factorization_centralBinom]
    symm
    apply prod_subset cover
    intro p hp h
    by_cases hpr : p.Prime
    · have hnP : p ≤ n := by
        by_contra! hg
        exact h (mem_union_right _ (mem_filter.mpr ⟨hp, hg, hpr⟩))
      have hsm : 2 * n / 3 < p := by
        by_contra! hle
        exact h (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hpr⟩))
      simp [f, Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hnP
        (by omega : 2 * n < 3 * p)]
    · simp [f, Nat.factorization_eq_zero_of_not_prime n.centralBinom hpr]
  rw [eqn, Finset.prod_union sep]
  apply Nat.mul_le_mul hlow
  refine (prod_le_prod (fun p _ => htop p)).trans ?_
  rw [prod_const]
  apply pow_right_mono₀ (by omega : 1 ≤ 2 * n)
  apply card_le_card
  intro p hp
  obtain ⟨hr, hgt, hpr⟩ := mem_filter.mp hp
  exact mem_primesInDyadicInterval.mpr ⟨le_of_lt hgt, by simpa using mem_range.mp hr, hpr⟩

open Filter Asymptotics Real

theorem dyadic_prime_count_lower (n : ℕ) (hn : 4 ≤ n)
    (hb : log (2 * (n : ℝ)) ≤ (log 4 / 24) * sqrt (2 * (n : ℝ))) :
    (log 4 / 12) * (n : ℝ) / log n ≤ (primesInDyadicInterval n).card := by
  let D := (primesInDyadicInterval n).card
  have hp' : 0 ≤ log (2 * (n : ℝ)) := Real.log_nonneg (by norm_cast; omega)
  have h4 : 0 < log 4 := by positivity
  have hnat := (Nat.four_pow_lt_mul_centralBinom n hn).le.trans
    (Nat.mul_le_mul_left n (centralBinom_le_with_interval_primes n (by omega)))
  change 4 ^ n ≤ n * ((2 * n) ^ (Nat.sqrt (2 * n)) * 4 ^ (2 * n / 3) * (2 * n) ^ D) at hnat
  have hre : (4 : ℝ) ^ n ≤
      (n : ℝ) * ((2 * (n : ℝ)) ^ (Nat.sqrt (2 * n)) *
        (4 : ℝ) ^ (2 * n / 3) * (2 * (n : ℝ)) ^ D) := by
    exact_mod_cast hnat
  have hnz : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hx := Real.log_le_log (by positivity) hre
  rw [Real.log_mul hnz (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow, Real.log_pow] at hx
  have hs : ((Nat.sqrt (2 * n) : ℕ) : ℝ) ≤ sqrt (2 * (n : ℝ)) := by
    exact_mod_cast (@Real.nat_sqrt_le_real_sqrt (2 * n))
  have hd : ((2 * n / 3 : ℕ) : ℝ) ≤ 2 * (n : ℝ) / 3 := by
    simpa using (@Nat.cast_div_le ℝ _ _ _ (2 * n) 3)
  have hsmall : log n + ((Nat.sqrt (2 * n) : ℕ) : ℝ) * log (2 * (n : ℝ)) ≤ (n : ℝ) * log 4 / 6 := by
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hmono : log n ≤ log (2 * (n : ℝ)) := Real.log_le_log hn0 (by linarith)
    have hu : 1 ≤ sqrt (2 * (n : ℝ)) := Real.one_le_sqrt.mpr (by norm_cast; omega)
    calc
      _ ≤ log (2 * (n : ℝ)) + sqrt (2 * (n : ℝ)) * log (2 * (n : ℝ)) := by gcongr
      _ ≤ 2 * (sqrt (2 * (n : ℝ)) * log (2 * (n : ℝ))) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hu) hp']
      _ ≤ 2 * (sqrt (2 * (n : ℝ)) * ((log 4 / 24) * sqrt (2 * (n : ℝ)))) := by gcongr
      _ = _ := by linear_combination (log 4 / 12) * (Real.sq_sqrt (by positivity : 0 ≤ 2 * (n : ℝ)))
  have hbig : log (2 * (n : ℝ)) ≤ 2 * log n := by
    rw [Real.log_mul (by norm_num) hnz]
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (by exact_mod_cast (show 2 ≤ n by omega) : (2 : ℝ) ≤ n)]
  have hlast := mul_le_mul_of_nonneg_left hbig (Nat.cast_nonneg D)
  have hmid := mul_le_mul_of_nonneg_right hd h4.le
  apply (div_le_iff₀ (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))).mpr
  change _ ≤ (D : ℝ) * log n
  linarith

end CvprLinfty.Layered.Proofs.PrimeDensity

namespace CvprLinfty.Layered.Proofs
end CvprLinfty.Layered.Proofs
