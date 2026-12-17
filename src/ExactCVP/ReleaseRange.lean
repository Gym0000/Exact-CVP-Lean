import ExactCVP.NetIsolation
import GDD.External.Primes.Density
import ExactCVP.ReleaseRangeBound

/-! # Uniform reciprocal-count bound

* `exists_bins` derives the two witnesses from a common count bound.
* `prime_probability` counts the uniform words mapping to half-open-interval primes.
* `range_point_rank` accepts local conditional probabilities only on good primes.
* `trial_point_rank` expands the signed and residue draws. Its only success
  hypothesis concerns the correct signed guess on forced replies.
* `trial_point_rank_packing` uses the same exponent `n * b` for every target
  in a fixed input ball.

The radius, primitive core, signed multiplier and good bins occur only in the
analysis. The draws in `rangeMean` are determined by the input exponent `H`.
-/

open GDD.Lattice GDD.External GDD.External.SD16 CVPRelease.Net Finset

namespace CVPRelease.Range

/-- Conditional probabilities of producing the target after the bin indices,
prime, signed coefficient and residues are fixed. Any remaining randomness is
included in these probabilities. -/
structure Trial (n : ℕ) where
  prob : (i j p : ℕ) → p.Prime → ℤ → GFH.Residues n p → Set.Icc (0 : ℝ) 1

variable {n : ℕ} (T : Trial n)

/-- Composite candidates fail. For primes we average over both signs,
the entire magnitude bin and all residue vectors. -/
noncomputable def Trial.branch (i j p : ℕ) : ℝ :=
  if hp : p.Prime then
    let : Fact p.Prime := ⟨hp⟩
    signedMean j (fun m z => (T.prob i j p hp m z : ℝ))
  else 0

theorem uniformMean_mem {α : Type*} [Fintype α] {f : α → ℝ}
    (hf : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) :
    uniformMean f ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨uniformMean_nonneg fun a => (hf a).1, ?_⟩
  by_cases h : Fintype.card α = 0
  · simp [uniformMean, h]
  apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h : (0 : ℝ) < Fintype.card α)).mpr
  simpa using sum_le_sum (s := univ) (fun a _ => (hf a).2)

theorem Trial.branch_mem (i j p : ℕ) : T.branch i j p ∈ Set.Icc (0 : ℝ) 1 := by
  unfold Trial.branch
  split
  · rename_i hp
    let : Fact p.Prime := ⟨hp⟩
    exact uniformMean_mem fun _ => uniformMean_mem fun _ => Subtype.property _
  · exact ⟨le_rfl, zero_le_one⟩

theorem Trial.nonnegative (H : ℕ) : NonnegativeOnDraws H T.branch :=
  fun i j _ _ _ p _ => (T.branch_mem i j p).1

/-- The full success probability is in the unit interval, including padding
and failures from composite draws. -/
theorem Trial.rangeMean_mem (H : ℕ) : rangeMean H T.branch ∈ Set.Icc (0 : ℝ) 1 := by
  unfold rangeMean binMean
  apply uniformMean_mem
  intro u
  apply uniformMean_mem
  intro v
  split
  · exact uniformMean_mem fun _ => T.branch_mem _ _ _
  · exact ⟨le_rfl, zero_le_one⟩

variable (B : Basis n) {x : E n}

/-- The success guarantee is needed only for good bins, primes in the
corresponding half-open interval, the correct multiplier and forced residues. -/
def Trial.SucceedsOnForced (hx : x ∈ B.points) (h0 : x ≠ 0) (H : ℕ) : Prop :=
  ∀ i j, GoodBins H (multiplier B hx h0).natAbs (need B (coreRadius B hx h0)) i j →
    ∀ p : ℕ, p ∈ Ico (2 ^ i) (2 * 2 ^ i) → ∀ hp : p.Prime,
      let : Fact p.Prime := ⟨hp⟩
      ∀ z, Forced B (coreRadius B hx h0) (primitiveCore B x hx h0) z →
        (2 : ℝ) / 3 ≤ (T.prob i j p hp (multiplier B hx h0) z : ℝ)

/-- Derive the conditional estimate, including the signed-guess mass, from
the fully specified trial. -/
theorem Trial.conditional (hx : x ∈ B.points) (h0 : x ≠ 0) {H : ℕ}
    (hc : T.SucceedsOnForced B hx h0 H) :
    ConditionalOnGoodPrimes B hx h0 H T.branch := by
  intro i j h p hm hp
  let : Fact p.Prime := ⟨hp⟩
  let f (m : ℤ) (z : GFH.Residues n p) : ℝ := T.prob i j p hp m z
  have hf (m z) : 0 ≤ f m z := (T.prob i j p hp m z).property.1
  refine ⟨f (multiplier B hx h0), hf _, hc i j h p hm hp, ?_⟩
  rw [Trial.branch, dite_eq_left hp]
  exact signedMean_lower h.min_abs h.max_abs hf

/-- Uniform rank bound for the full trial at any supplied exponent `H`. -/
theorem trial_point_rank (hn : 1 ≤ n) (hx : x ∈ B.points) (h0 : x ≠ 0)
    (H : ℕ) (hH : withinCount B x ≤ 2 ^ H) (hc : T.SucceedsOnForced B hx h0 H) :
    1 / (4718592 * ((H : ℝ) + 17) * (binCount H : ℝ) ^ 2 * withinCount B x) ≤
      rangeMean H T.branch :=
  range_point_rank B hn hx h0 H hH (T.nonnegative H) (T.conditional B hx h0 hc)

/-- Uniform rank bound for fixed input estimates. Both bin widths, the
modulus distribution and every factor in the overhead use `H = n * b`. -/
theorem trial_point_rank_packing (hn : 1 ≤ n) {U ell : ℝ} (b : ℕ)
    (hell : 0 < ell) (hmin : ell ≤ firstMinimum B.points)
    (hb : 1 + 2 * U / ell ≤ (2 : ℝ) ^ b)
    (hx : x ∈ B.points) (h0 : x ≠ 0) (hU : ‖x‖ ≤ U)
    (hc : T.SucceedsOnForced B hx h0 (n * b)) :
    1 / (4718592 * (((n * b : ℕ) : ℝ) + 17) * (binCount (n * b) : ℝ) ^ 2 * withinCount B x) ≤
      rangeMean (n * b) T.branch :=
  trial_point_rank T B hn hx h0 (n * b) (withinCount_packing B hell hmin hb x hU) hc

end CVPRelease.Range
