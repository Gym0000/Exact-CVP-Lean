import ExactCVP.ReleaseIntegerSampler
import ExactCVP.ReleaseReverse
import ExactCVP.ReleaseIntegerReverseBounds
import ExactCVP.ReleaseIntegerReverseLocal
import ExactCVP.ReleaseIntegerReverseBoundary

/-!
# Adaptive reverse sampling with the unreduced integer series coin

`program w p q c` is the reference map on a single flat tape. It calls
`IntegerSampler.program` on the prefix prescribed by the current center.
Chunk indices increase from left to right while draws proceed from right
to left. The undrawn part of each center argument is zero.

* `release` gives the exact output law, the Gaussian TV guarantee and the
  path certificate. `sampler_law` expands the threshold to `Series.coin`.
* `program_read` and `roll_words` give the addresses of the scalar prefix
  and its individual words. `program_congr` permits changes to unused bits.
* `program_accepted` and `program_timeout` distinguish the two branches.
  `kernel_mass` separates their contributions to the output atom and
  `any_timeout_le` bounds the event of any exhaustion on the flat tape.
* `ideal_mass`, `ideal_conditional_mass` and `program_conditional_mass`
  identify the product and the conditional laws at a suffix.
* `reachable_tickets` and `centerWidth_iff` characterize the center-size
  hypothesis. `support_bounds` covers every proposal at a supported state,
  including rejected candidates, and bounds the unreduced series registers.

Widths count bits of arithmetic operands. The reservation counts random
bits. Neither quantity measures execution time or the cost of computing
the supplied center.
-/

namespace CVPRelease.IntegerReverse

open GDD.Sampling
open Scalar (Tape)
open ScalarBounds (ratBits tapeBound attempts count lower radius coinBits)

variable {d w p : ℕ} {q : Fin d → ℚ} {c : Fin d → State d → ℚ}

/-- The rejected prefix ends with a strictly accepted pair. This includes
a genuine acceptance of the mode, even on the last available trial. -/
theorem program_accepted (hq : ∀ i, 0 < q i) (x : Tape (tapeBits d w p)) (i : Fin d)
    (ht : timeoutAt w p q c x i = false) :
    let z := program w p q c x
    let a := c i (before i z)
    let t := Scalar.chunk (w := tapeBound w p) x i
    ∃ j : Fin (attempts p),
      let r := roll p (q i) a t j
      (∀ l, l < j → attemptAt p (q i) a t l = none) ∧
      trials p (q i) a t = j.val + 1 ∧
      r.1.val < count (q i) a p ∧ z i = lower a (radius (q i) p) + r.1.val ∧
      r.2.val < IntegerSampler.ticket (q i) a (coinBits p) (z i) := by
  intro z a t
  obtain ⟨j, hf, ha, hn⟩ := accepted_result (p := p) (hq i) a t ht
  have he : z i = draw p (q i) a t := program_apply w p q c x i
  rw [← he] at ha
  exact ⟨j, hf, hn, (accepted_iff ..).mp ha⟩

/-- The exhaustion branch charges every slot and returns the shift's
lower-tie nearest integer at the actual suffix of the output. -/
theorem program_timeout (hq : ∀ i, 0 < q i) (x : Tape (tapeBits d w p)) (i : Fin d)
    (ht : timeoutAt w p q c x i = true) :
    let z := program w p q c x
    let a := c i (before i z)
    let t := Scalar.chunk (w := tapeBound w p) x i
    (∀ j, attemptAt p (q i) a t j = none) ∧
      trials p (q i) a t = attempts p ∧ z i = (ScalarDomain.shifted a).mode := by
  intro z a t
  obtain ⟨hn, hm⟩ := timeout_result (p := p) (hq i) a t ht
  exact ⟨(timedOut_iff (hq i) p a t).mp ht, hn, (program_apply w p q c x i).trans hm⟩

/-- To verify the output of another reader, it suffices to check its
coordinate equations whenever its reconstructed suffix is reachable.
Reverse induction supplies that reachability from the common tape. -/
theorem program_eq_of_reachable (hq : ∀ i, 0 < q i) (hw : ∀ i, ratBits (q i) ≤ w)
    (hp : 1 ≤ p) (x : Tape (tapeBits d w p)) (z : State d)
    (h : ∀ i, Reachable p q c i (before i z) →
      z i = draw p (q i) (c i (before i z)) (Scalar.chunk (w := tapeBound w p) x i)) :
    program w p q c x = z := by
  funext i
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    have he := before_congr ih
    have hr := (reachable_iff hq hw hp c i _).mpr ⟨x, he⟩
    rw [program_apply, he]
    exact (h i hr).symm

/-- Intrinsic full-window bound on a supported output. It needs no uniform
bound on the center function, using the actual local input width instead. -/
theorem supported_window (hq : ∀ i, 0 < q i) (hp : 1 ≤ p) {z : State d}
    (hz : z ∈ (reversePMF 0 d (kernel p q c)).support) (i : Fin d) :
    let a := c i (before i z)
    let W := ScalarBounds.inputBits (q i) a
    WindowBounds (q i) a W p ∧ CoinBounds (q i) a W p (z i) := by
  intro a W
  have h := ScalarBounds.intrinsic_bounds a (hq i) hp
  have hb : WindowBounds (q i) a W p :=
    ⟨h, fun k hk => coin_bounds (hq i) hp (h.candidate k hk)⟩
  exact ⟨hb, hb.series _ (((supported_iff hq p c z).mp hz) i).1⟩

/-- Joint guarantee for a single deterministic finite-tape map, including
dimension zero. The center function has no width or regularity hypothesis. -/
theorem release (hq : ∀ i, 0 < q i) (hw : ∀ i, ratBits (q i) ≤ w)
    (hp : 1 ≤ p) (c : Fin d → State d → ℚ) :
    let N := d * tapeBound w p
    let μ := (Draw.uniform (Fin N → Bool)).map (program w p q c)
    μ = reversePMF 0 d (kernel p q c) ∧
    GDD.Prob.tvDist μ (reversePMF 0 d (idealKernel q c hq)) ≤ (d : ℝ) / 2 ^ p ∧
    ∀ x : Fin N → Bool,
      let z := program w p q c x
      (∑ i, usage w p q c x i) ≤ N ∧
      ∀ i, Path w p (q i) (c i (before i z)) (Scalar.chunk x i) (z i) := by
  refine ⟨program_law hq hw hp c, program_tv hq hw hp c, fun x => ?_⟩
  have h := usage_le hq hw hp c x
  exact ⟨h.1.trans h.2, program_path hq hw hp c x⟩

-- Executable definitions, including the scalar program and tape layout.
#print axioms Series.coin
#print axioms IntegerSampler.ticket
#print axioms IntegerSampler.plan
#print axioms IntegerSampler.program
#print axioms tapeBits
#print axioms delta
#print axioms needed
#print axioms takeBits
#print axioms address
#print axioms Scalar.chunk
#print axioms Reverse.loop
#print axioms before
#print axioms draw
#print axioms program
#print axioms run
#print axioms trials
#print axioms roll
#print axioms attemptAt
#print axioms usedBits
#print axioms usage
#print axioms timedOut
#print axioms timeoutAt
#print axioms seriesWidth

-- Probability, support, path and arithmetic certificates.
#print axioms release
#print axioms program_law
#print axioms sampler_law
#print axioms program_tv
#print axioms fairBits_law
#print axioms fairBits_tv
#print axioms program_read
#print axioms program_congr
#print axioms program_eq_of_reachable
#print axioms local_law
#print axioms kernel_mass
#print axioms program_accepted
#print axioms program_timeout
#print axioms ticket_mode
#print axioms mode_accepts
#print axioms timeout_probability
#print axioms any_timeout_le
#print axioms program_mass
#print axioms ideal_mass
#print axioms ideal_conditional_mass
#print axioms program_conditional_mass
#print axioms supported_iff
#print axioms support_iff
#print axioms reachable_iff
#print axioms reachable_suffix
#print axioms centerWidth_iff
#print axioms supported_window
#print axioms support_bounds
#print axioms resources_at
#print axioms program_bounds
#print axioms signedBits_le
#print axioms seriesWidth_le

-- Regression theorems for concrete and degenerate inputs.
#print axioms empty
#print axioms zero_timeout
#print axioms integer_ones
#print axioms first_accept
#print axioms last_slot_boundary
#print axioms length_boundary
#print axioms adaptive_boundary
#print axioms cutoff_boundary

end CVPRelease.IntegerReverse
