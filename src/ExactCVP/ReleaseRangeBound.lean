import ExactCVP.ReleaseRangeSigned

/-! # Reciprocal rank bounds with an explicit common exponent

This interface permits arbitrary behavior on other bin pairs and composites,
subject only to nonnegativity. The conditional residue probabilities are local
to good primes and need not be defined on any other branch.
-/

open GDD.Lattice GDD.External GDD.External.SD16 CVPRelease.Net Finset

namespace CVPRelease.Range

variable {n : ℕ} (B : Basis n) {x : E n}

/-- On a good pair of bins and a prime in its interval, `pr z` is the
conditional success given residue vector `z` and the correct signed guess.
The last inequality credits only this guess to the total probability `q i j p`.
In particular, no success is required from incorrect guesses. -/
def ConditionalOnGoodPrimes (hx : x ∈ B.points) (h0 : x ≠ 0) (H : ℕ)
    (q : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ i j, GoodBins H (multiplier B hx h0).natAbs (need B (coreRadius B hx h0)) i j →
    ∀ p : ℕ, p ∈ Ico (2 ^ i) (2 * 2 ^ i) → ∀ hp : p.Prime,
      let : Fact p.Prime := ⟨hp⟩
      ∃ pr : GFH.Residues n p → ℝ,
        (∀ z, 0 ≤ pr z) ∧
        (∀ z, Forced B (coreRadius B hx h0) (primitiveCore B x hx h0) z →
          (2 : ℝ) / 3 ≤ pr z) ∧
        uniformMean pr / (2 * (2 : ℝ) ^ j) ≤ q i j p

variable {H i j p : ℕ} {q : ℕ → ℕ → ℕ → ℝ}

theorem ConditionalOnGoodPrimes.prime_lower (hn : 1 ≤ n) (hx : x ∈ B.points)
    (h0 : x ≠ 0) (hc : ConditionalOnGoodPrimes B hx h0 H q)
    (h : GoodBins H (multiplier B hx h0).natAbs (need B (coreRadius B hx h0)) i j)
    (hp : p ∈ Ico (2 ^ i) (2 * 2 ^ i)) (hprime : p.Prime) :
    1 / (786432 * (withinCount B x : ℝ)) ≤ q i j p := by
  let : Fact p.Prime := ⟨hprime⟩
  obtain ⟨pr, hpr, hforced, hq⟩ := hc i j h p hp hprime
  exact (point_rank_bin B hn hx h0 h hp pr hpr hforced).trans hq

/-- Before guessing the two bins, averaging over the actual offset costs
at most the factor `6 * (i + 1)` on any good pair. -/
theorem modulus_point_rank (hn : 1 ≤ n) (hx : x ∈ B.points) (h0 : x ≠ 0)
    (h : GoodBins H (multiplier B hx h0).natAbs (need B (coreRadius B hx h0)) i j)
    (hq : NonnegativeOnDraws H q) (hc : ConditionalOnGoodPrimes B hx h0 H q) :
    1 / (4718592 * ((i : ℝ) + 1) * withinCount B x) ≤ modulusMean i (q i j) := by
  have hp := fun p hp hprime => ConditionalOnGoodPrimes.prime_lower B hn hx h0 hc h
    (p := p) hp hprime
  have hi : 15 ≤ i := le_trans (by decide) h.min_i
  apply le_trans _ (modulusMean_lower hi (hq i j h.min_i h.max_i h.max_j) (by positivity) hp)
  exact le_of_eq (by rw [div_div]; ring)

/-- The full probability bound. The only numerical input to the bin
distribution is `H`. Its two independent uniform words each have
`Nat.clog 2 (H + 1)` bits. The constant is `786432 * 6`. -/
theorem range_point_rank (hn : 1 ≤ n) (hx : x ∈ B.points) (h0 : x ≠ 0)
    (H : ℕ) (hH : withinCount B x ≤ 2 ^ H) (hq : NonnegativeOnDraws H q)
    (hc : ConditionalOnGoodPrimes B hx h0 H q) :
    1 / (4718592 * ((H : ℝ) + 17) * (binCount H : ℝ) ^ 2 * withinCount B x) ≤
      rangeMean H q := by
  obtain ⟨i, j, h⟩ := exists_bins B hn hx h0 H hH
  have hp := fun p hp hprime => ConditionalOnGoodPrimes.prime_lower B hn hx h0 hc h
    (p := p) hp hprime
  apply le_trans _ (rangeMean_lower h.min_i h.max_i h.max_j hq (by positivity) hp)
  exact le_of_eq (by rw [div_div]; ring)

/-- A polynomial form of the bound, using less than a factor two of padding
per word. The sampler itself still draws from the same power-of-two ranges. -/
theorem range_point_rank_polynomial (hn : 1 ≤ n) (hx : x ∈ B.points) (h0 : x ≠ 0)
    (H : ℕ) (hH : withinCount B x ≤ 2 ^ H) (hq : NonnegativeOnDraws H q)
    (hc : ConditionalOnGoodPrimes B hx h0 H q) :
    1 / (18874368 * ((H : ℝ) + 17) * ((H : ℝ) + 1) ^ 2 * withinCount B x) ≤
      rangeMean H q := by
  have hcount := withinCount_pos B x
  have hbins := binCount_pos H
  have hb : (binCount H : ℝ) ≤ 2 * ((H : ℝ) + 1) := by exact_mod_cast (binCount_lt_twice H).le
  apply le_trans _ (range_point_rank B hn hx h0 H hH hq hc)
  apply one_div_le_one_div_of_le (by positivity)
  calc
    _ ≤ 4718592 * ((H : ℝ) + 17) * (2 * ((H : ℝ) + 1)) ^ 2 * withinCount B x := by gcongr
    _ = _ := by ring

/-- Packing fixes `H = n * b` before the target is selected. -/
theorem range_point_rank_packing (hn : 1 ≤ n) {U ell : ℝ} (b : ℕ)
    (hell : 0 < ell) (hmin : ell ≤ firstMinimum B.points)
    (hb : 1 + 2 * U / ell ≤ (2 : ℝ) ^ b)
    (hx : x ∈ B.points) (h0 : x ≠ 0) (hU : ‖x‖ ≤ U)
    (hq : NonnegativeOnDraws (n * b) q) (hc : ConditionalOnGoodPrimes B hx h0 (n * b) q) :
    1 / (4718592 * (((n * b : ℕ) : ℝ) + 17) * (binCount (n * b) : ℝ) ^ 2 * withinCount B x) ≤
      rangeMean (n * b) q :=
  range_point_rank B hn hx h0 (n * b) (withinCount_packing B hell hmin hb x hU) hq hc

end CVPRelease.Range
