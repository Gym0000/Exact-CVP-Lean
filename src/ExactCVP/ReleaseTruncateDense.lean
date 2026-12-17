import CVP.DenseSearch
import CVP.SearchTimeout
import CVP.RectangleWork
import ExactCVP.ReleaseTruncateBound
import Mathlib

/-!
# The dense orientation pays for a conditional kernel

The price uses the occupied lookup buckets and the rounded number of block
triples of each selected label. Coverage is counted using the upstream
binary hash lemma, separately from the charge. No success law is used in
either step.
-/

namespace CVPRelease.Truncate

open CVP CVP.Recombination CVP.SameCode CVP.MoveGeometry CVP.Parameters Finset
open CVP.BinaryFiber CVP.Sumset CVP.CompatibleBuckets
open scoped Classical Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]
  {L : AddSubgroup E} {U V S : Finset E} {p u v : E} {D a ρ δ : ℝ}
  {c : Schedule} {k n : ℕ}

/-- Average budget before multiplying by the cutoff factor. -/
def denseBudget (c : Schedule) (C n : ℕ) : ℕ := 16 * C * Nat.pow 2 (n - hot c n)

/-- The matched ordered pairs, with multiplicity. -/
noncomputable def pairCount (coord : L ≃+ (Fin n → ℤ)) (u : E) (U : Finset E)
    (φ : Draw k n) : ℕ :=
  let f := lookupKey coord u φ
  ∑ b ∈ active U f, #(U.filter fun x => f x = b) * #(U.filter fun y => f y + φ.2 = b)

/-- Integer arithmetic for the total charge given the two counts. -/
def priceOfCounts (fixed pairFee blockFee pairs blocks : ℕ) : ℕ :=
  fixed + pairFee * pairs + blockFee * blocks

/-- The full deterministic envelope from the dense lookup analysis. -/
noncomputable def drawPrice (coord : L ≃+ (Fin n → ℤ)) (u : E) (U V : Finset E)
    (fixed pairFee blockFee : ℕ) (φ : Draw k n) : ℕ :=
  priceOfCounts fixed pairFee blockFee (pairCount coord u U φ)
    (∑ i ∈ selected L coord U φ, triples L U (2 ^ block n) #V i)

/-- Coverage as a count on the actual draw type. -/
theorem coverage_half (coord : L ≃+ (Fin n → ℤ)) (hu : ParityTable L u U)
    (hp : p ∈ U) (hk : 2^k ≤ #U) :
    Fintype.card (Draw k n) ≤ 2 * #(univ.filter (covers coord U p : Draw k n → Prop)) := by
  have hit := selected_contains_half coord hu hp hk
  refine hit.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  exact fun _ h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩

/-- A lower-level interface for a separately budgeted rectangle search. -/
theorem orientation_accounting (coord : L ≃+ (Fin n → ℤ)) (hu : ParityTable L u U)
    (hp : p ∈ U) (hk : 2^k ≤ #U) {T : ℕ} (hT : 0 < T) (hv : T ≤ #V)
    (fixed pairFee blockFee B : ℕ) (cost : Draw k n → ℕ)
    (price : ∀ φ, cost φ ≤ fixed + pairFee * (∑ i ∈ selected L coord U φ, #(group L U i)) +
      blockFee * (∑ i ∈ selected L coord U φ, triples L U T #V i))
    (budget : (2^k * fixed + pairFee * #U^2) * T^3 +
      blockFee * (2 * #V * (area L U + T^2 * perimeter U)) ≤ (2^k * B) * T^3) :
    Accounting B cost (covers coord U p) :=
  ⟨coverage_half coord hu hp hk,
    orientation_cost coord hT hv hu.translated fixed pairFee blockFee B cost price budget⟩

/-- The two estimates underlying `dense_success`, with no probability premise.
The charge may be the price itself or any smaller deterministic upper bound. -/
theorem dense_accounting (sched : Fits c ρ δ) (B : (Fin n → ℤ) →+ E) (hB : B.range = L)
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
    (cost : Draw (Nat.log 2 #U) n → ℕ)
    (price : ∀ φ, cost φ ≤ drawPrice coord u U V fixed pairFee blockFee φ) :
    Accounting (denseBudget c C n) cost (covers coord U p) := by
  let k := Nat.log 2 #U
  have limitLe : 2^limit n ≤ (2 : ℕ)^(n - hot c n) :=
    Nat.pow_le_pow_right (by decide) (by have := (sched.integer n).padded; omega)
  have agg := full_block_price sched B hB e hu.translated hv.translated cell short ha
    len dense side ht
  dsimp only at agg
  rw [show (2 : ℝ)^(n - hot c n) = ((2^(n - hot c n) : ℕ) : ℝ) by push_cast; rfl] at agg
  obtain ⟨lo, _, pay⟩ := total_fee_bound_log _ _ _ _ _ _ _ _ _ (card_pos.mpr ⟨_, hp⟩)
    (len.trans limitLe) (len'.trans limitLe) fixedBound pairBound blockBound agg
  refine ⟨coverage_half coord hu hp lo, ?_⟩
  refine CostAccounting.total_cost_le_budget (Recombination.labels L U) (selected L coord U)
    (selected_sum coord U) fixed pairFee blockFee (denseBudget c C n) (fun i => #(group L U i))
    (triples L U (2^block n) #V) cost ?_ ?_
  · intro φ
    have h := price φ
    unfold drawPrice priceOfCounts pairCount at h
    dsimp only at h
    rw [lookup_count coord φ hu.translated] at h
    exact h
  · rw [group_count, show Fintype.card (Fin k → Bit) = 2^k by simp [Bit, ZMod.card]]
    exact pay

#print axioms denseBudget
#print axioms priceOfCounts
#print axioms pairCount
#print axioms drawPrice
#print axioms coverage_half
#print axioms orientation_accounting
#print axioms dense_accounting

end CVPRelease.Truncate
