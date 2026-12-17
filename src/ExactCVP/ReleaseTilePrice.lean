import ExactCVP.ReleaseTruncate
import ExactCVP.ReleaseWire
import ExactCVP.ReleaseTilePriceSelected
import ExactCVP.ReleaseTilePriceTranscript

/-!
# Padded signed block fees for dense truncation

* `height_encode_le` and `task_padSize` control the actual encoded block.
* `task_fee_rate` keeps the real exponent on the original side. The
  coefficient below is a polynomial in the solver constant and bit widths.
* `selected_blockFee` and `dense_blockFee` give integer witnesses.
  `denseFee_spec` supplies both inequalities for a concrete witness.
* `dense_signed_of_rate` applies the truncation theorem with that witness.
  `dense_signed_of_triangle` obtains the common time function from the solver.
* `joint_counts`, `joint_input_bound` and `joint_time_rate` concern actual
  supported transcripts. Bit counts are separate from the solver time.

The host's fixed and pair charges remain explicit. These are arithmetic
bounds and probability statements about the given laws.
-/

namespace CVPRelease.TilePrice

open CVP CVP.Recombination CVP.SameCode CVP.MoveGeometry CVP.Parameters Finset
open CVP.Sumset CVP.CompatibleBuckets Truncate
open scoped Classical

/-- Expanded form of the polynomial used in the rate. -/
theorem coefficient_eq (K w s : ℕ) :
    coefficient K w s =
      28 * (w + 3 * s + 1) * (16 * (w + 3 * s + 13)) * (K * (2 * (w + 4)) ^ 3) := rfl

/-- A polynomial in the rank itself suffices even before computing the
integer block division. -/
theorem denseCoefficient_le (K w n : ℕ) :
    denseCoefficient K w n ≤ coefficient K w (n + 1) := by
  have step : block n ≤ n := Nat.div_le_self n 10
  have hh : heightBound w (block n + 1) ≤ heightBound w (n + 1) := by
    unfold heightBound
    omega
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 28 hh)
    (Nat.mul_le_mul_left 16 (Nat.add_le_add_right hh 12)))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]
    {L : AddSubgroup E} {U V S : Finset E} {p u v y : E} {D a ρ δ scale : ℝ}
    {c : Schedule} {n w C₀ fixed pairFee : ℕ} {Z₀ : LinftySVP.Algorithm.Program}

section Dense

variable (sched : Fits c ρ δ) (B : (Fin n → ℤ) →+ E) (hB : B.range = L)
    (coord : L ≃+ (Fin n → ℤ)) (e : Endpoints L U V D a)
    (hu : ParityTable L u U) (hv : ParityTable L v V) (hp : p ∈ U)
    (cell : ∀ x ∈ U, Cell L 3 x) (short : ShortCover L a (2^hot c n) S) (ha : 0 ≤ a)
    (len : #U ≤ 2^limit n) (len' : #V ≤ 2^limit n)
    (dense : 2^n < #U * #V * 2^hot c n)
    (side : (perimeter U : ℝ) * #V ≤ 2 * (3 : ℝ)^((n : ℝ)/2) * (2 : ℝ)^hot c n * #U)
    (fixedBound : fixed ≤ C₀ * (#U + #V)) (pairBound : pairFee ≤ C₀)
    (hy : y ∈ V) (best : ‖p + y‖ ^ 2 ≤ D)
    (edge : E → E → ℤ) (pos : 0 < scale) (exactEdges : ExactEdges L U V edge scale)
    (hw : EligibleWidth L U V edge w)

include sched hB e hu hv hp cell short ha len len' dense side fixedBound pairBound
  hy best pos exactEdges hw

/-- Add the block coefficient to the common constant for the other two
charges. The saving is the schedule's own `theta c`. -/
theorem dense_signed_of_rate {T : ℕ → ℕ} {K : ℕ} (calls : Signed.Calls Z₀ T)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ)) :
    let budget := denseBudget c (C₀ + denseCoefficient K w n) n
    let cost := drawPrice (k := Nat.log 2 #U) coord u U V fixed pairFee (denseFee T w n)
    let attempt := selectedKernel (k := Nat.log 2 #U) Z₀ T (Nat.two_pow_pos (block n))
      hu hv ⟨y, hy⟩ edge coord
    7 / 24 ≤ ((answerLaw budget cost attempt (fun _ => Report.answer)).toOuterMeasure
        (answered (nearest L (u + v)))).toReal ∧
      ∀ φ r, some (φ, r) ∈ (cut budget cost attempt).support →
        chargedWork coord u U fixed pairFee φ r.time ≤ 16 * budget := by
  obtain ⟨bound, fees⟩ := denseFee_spec hu hv ⟨y, hy⟩ coord sched hw rate
  have base := Nat.le_add_right C₀ (denseCoefficient K w n)
  have extra := Nat.le_add_left (denseCoefficient K w n) C₀
  exact Truncate.dense_signed sched B hB coord e hu hv hp cell short ha len len' dense side
    (le_refl (theta c)) (fixedBound.trans (Nat.mul_le_mul_right _ base)) (pairBound.trans base)
    (bound.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr extra) (by positivity)))
    calls hy best edge pos exactEdges fees

/-- A standalone triangle solver supplies the same time function and rate
constant throughout the selected sweep, its cutoff, and its answer law. -/
theorem dense_signed_of_triangle (hz : Spec.Triangle Z₀ δ) :
    ∃ (T : ℕ → ℕ) (K : ℕ), 0 < K ∧
      (∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ)) ∧ Signed.Calls Z₀ T ∧
      let budget := denseBudget c (C₀ + denseCoefficient K w n) n
      let cost := drawPrice (k := Nat.log 2 #U) coord u U V fixed pairFee (denseFee T w n)
      let attempt := selectedKernel (k := Nat.log 2 #U) Z₀ T (Nat.two_pow_pos (block n))
        hu hv ⟨y, hy⟩ edge coord
      7 / 24 ≤ ((answerLaw budget cost attempt (fun _ => Report.answer)).toOuterMeasure
          (answered (nearest L (u + v)))).toReal ∧
        ∀ φ r, some (φ, r) ∈ (cut budget cost attempt).support →
          chargedWork coord u U fixed pairFee φ r.time ≤ 16 * budget := by
  obtain ⟨T, K, hK, rate, calls⟩ := Signed.calls_of_triangle Z₀ hz
  exact ⟨T, K, hK, rate, calls, dense_signed_of_rate sched B hB coord e hu hv hp cell short ha
    len len' dense side fixedBound pairBound hy best edge pos exactEdges hw calls rate⟩

end Dense

#print axioms coefficient_eq
#print axioms denseCoefficient_le
#print axioms dense_signed_of_rate
#print axioms dense_signed_of_triangle

end CVPRelease.TilePrice
