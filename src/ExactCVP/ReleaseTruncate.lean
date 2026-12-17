import CVP.DenseSearch
import CVP.SearchTimeout
import CVP.RectangleWork
import ExactCVP.ReleaseTranscript
import Mathlib
import ExactCVP.ReleaseTruncateBits
import ExactCVP.ReleaseTruncateSigned

/-!
# Truncating a randomized dense search

* `dense_kernel` keeps the hypotheses and prices of the dense orientation.
  Its trial premise is the probability of an actual event under a PMF.
  `dense_kernel_ennreal` uses the probability type of `Spec.Trial`.
* `dense_answers` projects records to optional answers and allows pathwise
  work below a deterministic envelope.
* `dense_signed` constructs that attempt from the selected signed blocks.
  The witness and its covering block are used only in the proof.

For a finite uniform draw, `Accounting.success` gives the more general
factor `7/16` times any nonnegative conditional guarantee. Specializing to
`2/3` gives `7/24`, so a quarter is available without any amplification.
-/

namespace CVPRelease.Truncate

open CVP CVP.Recombination CVP.SameCode CVP.MoveGeometry CVP.Parameters Finset
open CVP.Sumset CVP.CompatibleBuckets
open scoped Classical ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]
    {L : AddSubgroup E} {U V S : Finset E} {p u v y : E} {D a ρ δ : ℝ}
    {c : Schedule} {n : ℕ} {α β : Type*}

/- The dense hypotheses are shared by the variants below. -/
section Dense

variable (sched : Fits c ρ δ) (B : (Fin n → ℤ) →+ E) (hB : B.range = L)
    (coord : L ≃+ (Fin n → ℤ)) (e : Endpoints L U V D a)
    (hu : ParityTable L u U) (hv : ParityTable L v V) (hp : p ∈ U)
    (cell : ∀ x ∈ U, Cell L 3 x) (short : ShortCover L a (2^hot c n) S) (ha : 0 ≤ a)
    (len : #U ≤ 2^limit n) (len' : #V ≤ 2^limit n)
    (dense : 2^n < #U * #V * 2^hot c n)
    (side : (perimeter U : ℝ) * #V ≤ 2 * (3 : ℝ)^((n : ℝ)/2) * (2 : ℝ)^hot c n * #U)
    {t : ℝ} (ht : theta c ≤ t)
    {C fixed pairFee blockFee : ℕ}
    (fixedBound : fixed ≤ C * (#U + #V)) (pairBound : pairFee ≤ C)
    (blockBound : (blockFee : ℝ) ≤ C * ((2^block n : ℕ) : ℝ)^((3 : ℝ) - t))

include sched hB e hu hv hp cell short ha len len' dense side ht fixedBound pairBound blockBound

/-- A uniform binary map and offset followed by an arbitrary conditional
attempt. The per-draw work hypothesis is exactly the occupied-bucket and
rounded-block charge. Equality with the cutoff retains every supported
outcome of that draw. -/
theorem dense_kernel (hC : 0 < C) (cost : Draw (Nat.log 2 #U) n → ℕ)
    (attempt : Draw (Nat.log 2 #U) n → PMF α) (good : Draw (Nat.log 2 #U) n → Set α)
    (price : ∀ φ, let f := lookupKey coord u φ
      cost φ ≤ fixed + pairFee * (∑ b ∈ active U f, #(U.filter fun x => f x = b) *
        #(U.filter fun y => f y + φ.2 = b)) +
        blockFee * (∑ i ∈ selected L coord U φ, triples L U (2^block n) #V i))
    (trial : ∀ φ, covers coord U p φ → 2 / 3 ≤ ((attempt φ).toOuterMeasure (good φ)).toReal) :
    let budget := 16 * C * 2^(n - hot c n)
    0 < budget ∧
      (∑ φ, cost φ) ≤ Fintype.card (Draw (Nat.log 2 #U) n) * budget ∧
      1 / 4 ≤ ((cut budget cost attempt).toOuterMeasure (hits good)).toReal ∧
      ∀ φ x, some (φ, x) ∈ (cut budget cost attempt).support → cost φ ≤ 16 * budget := by
  intro budget
  have account := dense_accounting sched B hB coord e hu hv hp cell short ha len len' dense
    side ht fixedBound pairBound blockBound cost price
  exact ⟨by unfold budget; positivity, account.total,
    account.quarter attempt good trial (fun φ _ => cost φ) (fun _ _ _ => le_rfl)⟩

/-- Direct interface for extended nonnegative probability masses, together
with the exact support criterion at and below the threshold. -/
theorem dense_kernel_ennreal (cost : Draw (Nat.log 2 #U) n → ℕ)
    (attempt : Draw (Nat.log 2 #U) n → PMF α) (good : Draw (Nat.log 2 #U) n → Set α)
    (price : ∀ φ, cost φ ≤ drawPrice coord u U V fixed pairFee blockFee φ)
    (trial : ∀ φ, covers coord U p φ → (2 : ℝ≥0∞) / 3 ≤ (attempt φ).toOuterMeasure (good φ)) :
    let budget := denseBudget c C n
    (1 : ℝ≥0∞) / 4 ≤ (cut budget cost attempt).toOuterMeasure (hits good) ∧
      (cut budget cost attempt none).toReal ≤ 1 / 16 ∧
      ∀ φ x, some (φ, x) ∈ (cut budget cost attempt).support ↔
        cost φ ≤ 16 * budget ∧ x ∈ (attempt φ).support := by
  have account := dense_accounting sched B hB coord e hu hv hp cell short ha len len' dense
    side ht fixedBound pairBound blockBound cost price
  exact ⟨account.quarter_ennreal attempt good trial, timeout_le attempt account.total,
    mem_cut_iff _ _ _⟩

/-- One can instead supply an envelope for the work of every outcome.
The returned PMF contains the actual answers. A missing answer or a
timeout contributes no mass to the displayed success event. -/
theorem dense_answers (cost : Draw (Nat.log 2 #U) n → ℕ)
    (attempt : Draw (Nat.log 2 #U) n → PMF α) (extract : Draw (Nat.log 2 #U) n → α → Option β)
    (good : Set β) (work : Draw (Nat.log 2 #U) n → α → ℕ)
    (price : ∀ φ, cost φ ≤ drawPrice coord u U V fixed pairFee blockFee φ)
    (bound : ∀ φ, ∀ x ∈ (attempt φ).support, work φ x ≤ cost φ)
    (trial : ∀ φ, covers coord U p φ →
      2 / 3 ≤ ((attempt φ).toOuterMeasure (extract φ ⁻¹' answered good)).toReal) :
    let budget := denseBudget c C n
    7 / 24 ≤ ((answerLaw budget cost attempt extract).toOuterMeasure (answered good)).toReal ∧
      ∀ φ x, some (φ, x) ∈ (cut budget cost attempt).support → work φ x ≤ 16 * budget := by
  have account := dense_accounting sched B hB coord e hu hv hp cell short ha len len' dense
    side ht fixedBound pairBound blockBound cost price
  exact ⟨account.answers attempt extract good trial, retained_bound _ _ _ work bound⟩

/-- An answer-bearing instance with no conditional success premise.
The signed trials use the same solver and time function throughout.
The remaining fee hypothesis charges each actual signed block under
that function. The time conclusion adds the fixed and pair charges to
the realized solver times, including all calls in failed trials. -/
theorem dense_signed {Z₀ : LinftySVP.Algorithm.Program} {T : ℕ → ℕ}
    (calls : Signed.Calls Z₀ T) (hy : y ∈ V) (best : ‖p + y‖ ^ 2 ≤ D)
    (edge : E → E → ℤ) {scale : ℝ} (pos : 0 < scale) (exactEdges : ExactEdges L U V edge scale)
    (fees : ∀ (φ : Draw (Nat.log 2 #U) n),
      ∀ j ∈ selectedTasks hu hv ⟨y, hy⟩ edge (2^block n) coord φ, j.fee T ≤ blockFee) :
    let budget := denseBudget c C n
    let cost := drawPrice (k := Nat.log 2 #U) coord u U V fixed pairFee blockFee
    let attempt := selectedKernel (k := Nat.log 2 #U) Z₀ T (Nat.two_pow_pos (block n))
      hu hv ⟨y, hy⟩ edge coord
    7 / 24 ≤ ((answerLaw budget cost attempt (fun _ => Report.answer)).toOuterMeasure
        (answered (nearest L (u + v)))).toReal ∧
      ∀ φ r, some (φ, r) ∈ (cut budget cost attempt).support →
        chargedWork coord u U fixed pairFee φ r.time ≤ 16 * budget := by
  have account := dense_accounting sched B hB coord e hu hv hp cell short ha len len' dense
    side ht fixedBound pairBound blockBound (drawPrice coord u U V fixed pairFee blockFee)
    (fun _ => le_rfl)
  exact selected_cut hu hv ⟨y, hy⟩ edge coord calls e hp hy best pos exactEdges fees account

end Dense

#print axioms dense_kernel
#print axioms dense_kernel_ennreal
#print axioms dense_answers
#print axioms dense_signed

end CVPRelease.Truncate
