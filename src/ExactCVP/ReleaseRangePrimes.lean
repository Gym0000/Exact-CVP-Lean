import ExactCVP.NetIsolation
import GDD.External.Primes.Density

/-! # Uniform dyadic prime candidates

Translation of an `i`-bit word is a bijection onto a half-open interval.
The closed-interval prime bound loses no primes at its upper endpoint.
-/

open GDD.External GDD.External.SD16 Finset

namespace CVPRelease.Range

/-- Translate a uniform word of length `i` to a modulus candidate. -/
def candidate (i : ℕ) (t : Fin (Nat.pow 2 i)) : ℕ := Nat.pow 2 i + t.val

theorem candidate_eq (i : ℕ) (t : Fin (2 ^ i)) : candidate i t = 2 ^ i + t.val := rfl

theorem candidate_mem (i : ℕ) (t : Fin (2 ^ i)) :
    candidate i t ∈ Ico (2 ^ i) (2 * 2 ^ i) := by
  rw [mem_Ico, candidate_eq]
  omega

theorem candidate_injective (i : ℕ) : Function.Injective (candidate i) := by
  intro s t h
  exact Fin.ext (Nat.add_left_cancel h)

theorem exists_candidate {i p : ℕ} (hp : p ∈ Ico (2 ^ i) (2 * 2 ^ i)) :
    ∃ t, candidate i t = p := by
  rw [mem_Ico] at hp
  have ht : p - 2 ^ i < 2 ^ i := by omega
  exact ⟨⟨p - 2 ^ i, ht⟩, Nat.add_sub_of_le hp.1⟩

/-- Count the favorable words themselves, including the word zero when
its translate is prime. The total number of words is exactly `2 ^ i`. -/
theorem prime_candidates_card (i : ℕ) :
    (univ.filter fun t : Fin (2 ^ i) => (candidate i t).Prime).card =
      ((Ico (2 ^ i) (2 * 2 ^ i)).filter Nat.Prime).card := by
  refine card_bij (fun t _ => candidate i t) (fun t ht =>
    mem_filter.mpr ⟨candidate_mem i t, (mem_filter.mp ht).2⟩)
    (fun _ _ _ _ he => candidate_injective i he) ?_
  intro p hp
  obtain ⟨hm, hprime⟩ := mem_filter.mp hp
  obtain ⟨t, rfl⟩ := exists_candidate hm
  exact ⟨t, mem_filter.mpr ⟨mem_univ _, hprime⟩, rfl⟩

/-- The upper endpoint is composite as soon as `Y > 1`. -/
theorem primes_Icc_eq_Ico {Y : ℕ} (hY : 1 < Y) :
    (Icc Y (2 * Y)).filter Nat.Prime = (Ico Y (2 * Y)).filter Nat.Prime := by
  ext p
  simp only [mem_filter, mem_Icc, mem_Ico]
  constructor
  · rintro ⟨⟨hl, hu⟩, hp⟩
    refine ⟨⟨hl, hu.lt_of_ne ?_⟩, hp⟩
    rintro rfl
    exact Nat.not_prime_mul (by decide) hY.ne' hp
  · exact fun h => ⟨⟨h.1.1, h.1.2.le⟩, h.2⟩

/-- Substituting `Y = 2 ^ i` into the explicit density bound cancels
`log 2` exactly. This includes the threshold `Y = 32768`. -/
theorem prime_fraction (i : ℕ) (hi : 15 ≤ i) :
    1 / (6 * ((i : ℝ) + 1)) ≤
      (((Ico (2 ^ i) (2 * 2 ^ i)).filter Nat.Prime).card : ℝ) / (2 : ℝ) ^ i := by
  have hY : 32768 ≤ (2 : ℕ) ^ i :=
    (show 32768 = (2 : ℕ) ^ 15 by decide).le.trans (Nat.pow_le_pow_right (by decide) hi)
  have hd := Primes.prime_density_explicit (2 ^ i) hY
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog : Real.log (2 * (2 : ℝ) ^ i) = ((i : ℝ) + 1) * Real.log 2 := by
    rw [← pow_succ', Real.log_pow, Nat.cast_add, Nat.cast_one]
  rw [primes_Icc_eq_Ico (by omega : 1 < (2 : ℕ) ^ i), Nat.cast_pow, Nat.cast_ofNat,
    hlog4, hlog] at hd
  apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ i)).mpr
  apply le_trans _ hd
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply le_of_eq
  field_simp
  ring

/-- The probability of a prime for the actual uniform offset draw. -/
theorem prime_probability_eq (i : ℕ) :
    uniformProb {t : Fin (2 ^ i) | (candidate i t).Prime} =
      (((Ico (2 ^ i) (2 * 2 ^ i)).filter Nat.Prime).card : ℝ) / (2 : ℝ) ^ i := by
  have he : {t : Fin (2 ^ i) | (candidate i t).Prime} =
      (↑(univ.filter fun t : Fin (2 ^ i) => (candidate i t).Prime) : Set _) := by
    ext
    simp
  rw [he, uniformProb, Set.ncard_coe_finset, prime_candidates_card, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat]

theorem prime_probability (i : ℕ) (hi : 15 ≤ i) :
    1 / (6 * ((i : ℝ) + 1)) ≤ uniformProb {t : Fin (2 ^ i) | (candidate i t).Prime} := by
  rw [prime_probability_eq]
  exact prime_fraction i hi

end CVPRelease.Range
