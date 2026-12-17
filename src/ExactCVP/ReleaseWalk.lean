import ExactCVP.ReleaseAVWMinimum
import ReleaseSpec
import Mathlib
import ExactCVP.ReleaseWalkConditional
import ExactCVP.ReleaseWalkUniform

/-!
# Randomized minimum search for signed balanced blocks

The initial experiment chooses a single multiplier, then makes adaptive
decision calls and verifies the decoded point. The decision kernel is
needed at just the computed padded size. The hypothesis concerns each
bounded input separately.

* `signedTrial` is the executable description of a finite experiment.
* `signedPMF` gives its distribution using the supplied decision kernel.
* `signed_success` and `signed_failure` bound the probability of returning
  the unique first minimum and of every other outcome, respectively.
-/

namespace CVPRelease.Walk

open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum

variable {N : ℕ}

/-- The padded side is 2^j. The multiplier needs 10j + h + 3 bits. -/
def multiplierBits (N h : ℕ) : ℕ :=
  ((max 2 (max N h) - 1).log2 + 1) * 10 + (h + 3)

theorem multiplier_count (N h : ℕ) :
    2 ^ multiplierBits N h = (padSize N h)^10 * 2^(h+3) := by
  unfold multiplierBits padSize
  rw [Nat.pow_add, Nat.pow_mul]

/-- On input AB, BC, CA compute the encoding, height and padding, then
use the initial bit string as a single multiplier for all levels. -/
def signedTrial (hN : 0 < N) (A B C : Edge N) :
    Experiment (padSize N (height (encode A B C))) (Option (Coord N)) :=
  let x := encode A B C
  let h := height x
  ⟨multiplierBits N h, fun r => checked hN x (padSize N h) h r.val⟩

/-- Actual PMF of the verified signed trial, including the abort outcome. -/
noncomputable def signedPMF (hN : 0 < N) (A B C : Edge N)
    (K : Kernel (padSize N (height (encode A B C)))) : PMF (Option (Coord N)) :=
  (signedTrial hN A B C).eval K

/-- No correctness or probability hypothesis is needed for this bound. -/
theorem signed_query_bound (hN : 0 < N) (A B C : Edge N) :
    ∀ r, ((signedTrial hN A B C).plan r).depth ≤ 28 * height (encode A B C) :=
  fun r => checked_depth hN (encode A B C) _ _ r.val

theorem signed_legal (hN : 0 < N) (A B C : Edge N) :
    ∀ r, ((signedTrial hN A B C).plan r).Legal :=
  fun r => checked_legal hN (encode A B C) (padSize_spec N _).2.1 _ r.val

/-- Even a completely unreliable kernel can only produce outcomes with
a bounded transcript of legal queries and supported answers. -/
theorem signed_support (hN : 0 < N) (A B C : Edge N)
    {K : Kernel (padSize N (height (encode A B C)))} {out : Option (Coord N)}
    (mem : out ∈ (signedPMF hN A B C K).support) :
    ∃ r xs, ((signedTrial hN A B C).plan r).Trace xs out ∧
      xs.length ≤ 28 * height (encode A B C) ∧
      ∀ qb ∈ xs, Valid qb.1 ∧ qb.2 ∈ (K qb.1).support := by
  rw [signedPMF, Experiment.eval, PMF.mem_support_bind_iff] at mem
  obtain ⟨r, _, hr⟩ := mem
  obtain ⟨xs, tr, ans⟩ := Tree.trace_of_support K hr
  exact ⟨r,xs,tr,tr.length_le.trans (signed_query_bound hN A B C r),
    fun qb h => ⟨tr.valid (signed_legal hN A B C r) qb h, ans qb h⟩⟩

/-- Average over the uniform multiplier and all the adaptive kernel
draws. Ties are always resolved in favor of the same least label on
the success event. No bound is imposed on the signed input weights. -/
theorem signed_success (hN : 0 < N) (A B C : Edge N)
    {K : Kernel (padSize N (height (encode A B C)))} {η : ℝ} (ok : Accurate K η) :
    let h := height (encode A B C)
    ∃! p, First A B C p ∧
      1 - (5/16 + 28 * (h : ℝ) * η) ≤ (signedPMF hN A B C K (some p)).toReal := by
  intro h
  let x := encode A B C
  let P := padSize N h
  let failures := bad (P^10) (2^(h+3)) (truePath x h)
  obtain ⟨fit, hp, hle, power, _⟩ := padSize_spec N h
  have hx : Fits x h := height_spec x
  have count : 16 * failures.length ≤ 5 * 2 ^ multiplierBits N h := by
    rw [multiplier_count]
    exact block_failure hp fit hle power (truePath x h)
      (truePath_length x h).le (truePath_small hN hx)
  obtain ⟨p, best, hit⟩ := signed_conditional hN A B C fit hp hx ok
  refine ⟨p, ⟨best, ?_⟩, fun q hq => hq.1.unique best⟩
  have hη := ok.nonneg hp
  refine uniform_loss (Nat.two_pow_pos (multiplierBits N h))
    (fun r => (checked hN x P h r.val).eval K) (some p) failures count (by positivity) ?_
  intro r good
  exact hit r.val (r.isLt.trans_eq (multiplier_count N h)) good

/-- The canonical point depends only on the input, even across different
kernels and error bounds. Computing the minimum here is for analysis only. -/
theorem first_iff_decode (hN : 0 < N) (A B C : Edge N) (p : Coord N) :
    First A B C p ↔ p = decode hN (minimum (encode A B C) 0) := by
  obtain ⟨q, found, best⟩ := recover hN A B C
  obtain ⟨eq, dec⟩ := verify_sound hN (encode A B C) found
  rw [Option.some.inj eq, dec]
  exact ⟨fun hp => hp.unique best, fun e => e.symm ▸ best⟩

/-- Abort, a non-minimum, and a noncanonical tie all count as errors. -/
theorem signed_failure (hN : 0 < N) (A B C : Edge N)
    {K : Kernel (padSize N (height (encode A B C)))} {η : ℝ} (ok : Accurate K η) :
    let h := height (encode A B C)
    ∃ p, First A B C p ∧
      ((signedPMF hN A B C K).toOuterMeasure {out | out ≠ some p}).toReal ≤
        5/16 + 28 * (h : ℝ) * η := by
  intro h
  obtain ⟨p, ⟨best, hit⟩, _⟩ := signed_success hN A B C ok
  refine ⟨p,best,?_⟩
  rw [miss_mass]
  linarith only [hit]

/-- A useful error budget for the public two-thirds success threshold. -/
theorem signed_two_thirds (hN : 0 < N) (A B C : Edge N)
    {K : Kernel (padSize N (height (encode A B C)))} {η : ℝ} (ok : Accurate K η)
    (budget : 28 * (height (encode A B C) : ℝ) * η ≤ 1/48) :
    let p := decode hN (minimum (encode A B C) 0)
    First A B C p ∧ 2/3 ≤ (signedPMF hN A B C K (some p)).toReal := by
  obtain ⟨q, ⟨best, hit⟩, _⟩ := signed_success hN A B C ok
  rw [← (first_iff_decode hN A B C q).mp best]
  exact ⟨best, by linarith only [hit, budget]⟩

end CVPRelease.Walk
