import ExactCVP.ReleaseOriginalHit
import ExactCVP.ReleaseProjected
import ExactCVP.ReleaseCoverTable

/-!
# Complete projected suffix tables from repeated auxiliary trees

* `point_hit` bounds the probability for each point in a single capped output.
* `coverage` and `coverage_dyadic` control simultaneous coverage.
* `table` processes finite routed records using only observed scores.
  `table_eq_iff` identifies its exact success event.
* `failure_le` and `failure_dyadic` give the corresponding unconditional
  guarantees on the raw history. `complete` includes the Gaussian truncation
  guarantee for the returned finite set.

Here `n₀` is the original rank, `n` the current rank, `j + 1` the tree depth
and `k` the requested number of bits of confidence. No machine cost is assigned.
-/

noncomputable section
namespace CVPRelease.Cover

open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.RankGap CVP.ParityMass
open GDD.Prob

variable {m n n₀ N j w B : ℕ} {E : Type*} [NormedAddCommGroup E] {K : AddSubgroup E}
    (e : K ≃+ ((Fin (15 * 0) ⊕ Fin m) → ℤ)) (M : Maps (15 * 0) m)
    (b : K ≃+ Vec n) (order : Fin n ≃ Fin (15 * 0) ⊕ Fin m)
    {s' q Q : ℝ} (t : E)

/-- Push the independent finite record law through the reference postprocessor.
The law is defined on all inputs, without conditioning. -/
def tableLaw (q : ℝ) (n₀ N : ℕ) [NeZero N] (j w : ℕ)
    (sample : (Fin B → Bool) → Vec n) (R : ℕ) : PMF (Finset K) :=
  (iidList (batchLaw N j w sample) R).map (table e M b order t q n₀ w)

variable [NeZero N] (sample : (Fin B → Bool) → Vec n)
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology K]
    (hj : 3 ≤ j) (hN : N = 4 ^ (j + 1)) (hw : (2 * (j + 1) + 1) * (j + 1) + 4 ≤ w)
    (hq : 0 < q) (hn₀ : 4 ≤ n₀) (hQ : 2 * (n₀ : ℝ) ≤ Q) (hscale : Q ^ 2 * q ≤ s')
    (light : 2 * N * mass (K : Set E) s' ≤ (2 : ℝ) ^ w)
    (prec : ((2 ^ (n + 4 * w) : ℕ) : ℝ) *
      tvDist (TreeHit.leaf (d := 0) e M b t (width_pos hq hn₀ hQ hscale) (j + 1))
        ((Poisson.uniform (Fin B → Bool)).map sample) ≤ 1 / (2 : ℝ) ^ w / 16)

include hj hN hw hq hn₀ hQ hscale light prec

/-- Failure on the actual history has the same exponential upper bound
as missing at least one member of the full projected table. -/
theorem failure_le (R : ℕ) :
    eventProb (iidList (batchLaw N j w sample) R)
        {h | table e M b order t q n₀ w h ≠ Projected.A K (-t) q ((n₀ : ℝ) ^ 3)} ≤
      (Projected.A K (-t) q ((n₀ : ℝ) ^ 3)).card *
        Real.exp (-(R : ℝ) / (16 * 2 ^ w)) := by
  rw [failure_eq_miss]
  exact coverage e M b order t sample hj hN hw hq hn₀ hQ hscale light prec R

/-- At the stated integer budget, the probability of returning an incorrect
finite set is at most 2⁻ᵏ. This includes an empty result as a failure. -/
theorem failure_dyadic (k : ℕ) :
    eventProb (iidList (batchLaw N j w sample) (repetitions n w k))
        {h | table e M b order t q n₀ w h ≠ Projected.A K (-t) q ((n₀ : ℝ) ^ 3)} ≤
      1 / (2 : ℝ) ^ k := by
  rw [failure_eq_miss]
  exact coverage_dyadic e M b order t sample hj hN hw hq hn₀ hQ hscale light prec k

/-- Probability mass at the unique correct answer, including all ties. -/
theorem success (k : ℕ) :
    1 - 1 / (2 : ℝ) ^ k ≤
      eventProb (tableLaw e M b order t q n₀ N j w sample (repetitions n w k))
        {Projected.A K (-t) q ((n₀ : ℝ) ^ 3)} := by
  have h := failure_dyadic e M b order t sample hj hN hw hq hn₀ hQ hscale light prec k
  rw [tableLaw, eventProb_map]
  exact sub_le_comm.mp ((eventProb_compl _ _).symm.trans_le h)

/-- When the rank has not increased, with the same high probability the
returned table is exact, is small, and has a positive normalizer. Its
renormalized weights have total variation at most 2^(-n₀³) from the full
shifted Gaussian. The series certificate also proves summability. -/
theorem complete (hr : n ≤ n₀) (k : ℕ) :
    1 - 1 / (2 : ℝ) ^ k ≤
      eventProb (tableLaw e M b order t q n₀ N j w sample (repetitions n w k))
        {T | T = Projected.A K (-t) q ((n₀ : ℝ) ^ 3) ∧
          (T.card : ℝ) ≤ 2 ^ (n + w) ∧
          0 < ∑ z ∈ T, Projected.w K (-t) q z ∧
          ∃ ε ≤ (2 : ℝ) ^ (-((n₀ : ℝ) ^ 3)),
            HasSum (fun z : K =>
              |(T : Set K).indicator (Projected.w K (-t) q) z /
                (∑ i ∈ T, Projected.w K (-t) q i) -
                Projected.w K (-t) q z / (∑' i, Projected.w K (-t) q i)| / 2) ε} := by
  refine (success e M b order t sample hj hN hw hq hn₀ hQ hscale light prec k).trans
    (eventProb_mono _ ?_)
  intro T hT
  change T = Projected.A K (-t) q ((n₀ : ℝ) ^ 3) at hT
  subst T
  have rank : Discrete.rank K ≤ n₀ := (Grid.rank_of_coords K b).trans_le hr
  exact ⟨rfl, card_le K b t hq hn₀ hQ hscale light,
    Projected.sum_A_pos K (-t) q (by positivity),
    _, Projected.omitted_fraction_cubic K (-t) hq hn₀ rank,
    Projected.hasSum_tv K (-t) hq (by positivity)⟩

end CVPRelease.Cover
