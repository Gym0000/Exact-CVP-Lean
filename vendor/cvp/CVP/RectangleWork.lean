module

public import CVP.RectangleLabels
public import CVP.SignedPerimeter
public import CVP.BlockSearch
public import CVP.CostAccounting
public import CVP.SearchTimeout
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Work and success for the selected rectangles

The offset, shared by all groups, is the only source of randomness
needed to average the amount of work. Matrix randomness is required
for coverage. The time cutoff can be correlated with that coverage.
-/

@[expose] public section
noncomputable section
namespace CVP.Recombination
open Finset BinaryFiber BlockSearch Sumset
open scoped Classical Pointwise

abbrev Draw (k n : ℕ) := Maps k n × (Fin k → Bit)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : AddSubgroup E} {u p : E} {U : Finset E} {k n : ℕ}

theorem selected_sum (e : L ≃+ (Fin n → ℤ)) (U : Finset E) (cost : E ⧸ L → ℕ) :
    (∑ φ : Draw k n, ∑ i ∈ selected L e U φ, cost i) =
      Fintype.card (Maps k n) * ∑ i ∈ labels L U, cost i :=
  FiniteAveraging.sum_chosen (labels L U) (fun (M : Maps k n) i => M.mulVec (tagCode L e i)) cost

variable [DecidableEq E]

def triples (L : AddSubgroup E) (U : Finset E) (T v : ℕ) (i : E ⧸ L) :=
  blocks #(W L U i) T * blocks #(Z L U i) T * blocks v T

theorem total_blocks {T v : ℕ} (hT : 0 < T) (hv : T ≤ v) (tr : ∀ x ∈ U, x-u ∈ L) :
    (∑ i ∈ labels L U, triples L U T v i) * T^3 ≤
      2*v*(area L U + T^2 * perimeter U) := by
  have h := block_search_rounding (labels L U) (fun i => #(W L U i))
    (fun i => #(Z L U i)) T v
    (fun _ hi => card_pos.mpr (nonempty hi).1)
    (fun _ hi => card_pos.mpr (nonempty hi).2) hT hv
  rw [perimeter_eq tr] at h
  exact h

theorem selected_pairs (e : L ≃+ (Fin n → ℤ)) (U : Finset E) :
    (∑ φ : Draw k n, ∑ i ∈ selected L e U φ, #(group L U i)) =
      Fintype.card (Maps k n) * #U^2 := by
  rw [selected_sum, group_count]

theorem selected_blocks (e : L ≃+ (Fin n → ℤ)) {T v : ℕ}
    (hT : 0 < T) (hv : T ≤ v) (tr : ∀ x ∈ U, x-u ∈ L) :
    (∑ φ : Draw k n, ∑ i ∈ selected L e U φ, triples L U T v i) * T^3 ≤
      Fintype.card (Maps k n) * (2*v*(area L U + T^2 * perimeter U)) := by
  rw [selected_sum,mul_assoc]
  exact Nat.mul_le_mul_left _ (total_blocks hT hv tr)

def covers (e : L ≃+ (Fin n → ℤ)) (U : Finset E) (p : E) (φ : Draw k n) : Prop :=
  ∃ i ∈ selected L e U φ, p ∈ W L U i + Z L U i

/-- Sum the actual pair and block counts. The per-pair and per-block
prices can include a common polynomial. The threshold test does not
require real-valued executable arithmetic. -/
theorem orientation_cost (e : L ≃+ (Fin n → ℤ)) {T v : ℕ}
    (hT : 0 < T) (hv : T ≤ v) (tr : ∀ x ∈ U, x-u ∈ L)
    (fixed pairFee blockFee B : ℕ) (cost : Draw k n → ℕ)
    (perDraw : ∀ φ, cost φ ≤ fixed + pairFee*(∑ i ∈ selected L e U φ, #(group L U i)) +
      blockFee*(∑ i ∈ selected L e U φ, triples L U T v i))
    (budget : (2^k*fixed + pairFee* #U^2)*T^3 +
      blockFee*(2*v*(area L U + T^2*perimeter U)) ≤ (2^k*B)*T^3) :
    (∑ φ, cost φ) ≤ Fintype.card (Draw k n) * B := by
  refine CostAccounting.total_cost_le_budget (labels L U) (selected L e U)
    (selected_sum e U) fixed pairFee blockFee B (fun i => #(group L U i))
    (triples L U T v) cost perDraw ?_
  have card : Fintype.card (Fin k → Bit) = 2^k := by simp [Bit,ZMod.card]
  rw [group_count,card]
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hT 3)
  rw [add_mul,mul_assoc blockFee]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left blockFee (total_blocks hT hv tr)) _).trans budget

/-- The designated minimizing representation is fixed before the
multiplier of its block. Other blocks need not succeed simultaneously. -/
theorem orientation_success (e : L ≃+ (Fin n → ℤ)) (hU : ParityTable L u U)
    (hp : p ∈ U) (hk : 2^k ≤ #U) (T v : ℕ) (hT : 0 < T) (hv : T ≤ v)
    (fixed pairFee blockFee B : ℕ) (hB : 0 < B)
    (cost : Draw k n → ℕ) (pr : Draw k n → ℝ)
    (perDraw : ∀ φ, cost φ ≤ fixed + pairFee*(∑ i ∈ selected L e U φ, #(group L U i)) +
      blockFee*(∑ i ∈ selected L e U φ, triples L U T v i))
    (budget : (2^k*fixed + pairFee* #U^2)*T^3 +
      blockFee*(2*v*(area L U + T^2*perimeter U)) ≤ (2^k*B)*T^3)
    (nn : ∀ φ, 0 ≤ pr φ)
    (trial : ∀ φ, covers e U p φ → 11/16 ≤ pr φ) :
    (Fintype.card (Draw k n):ℝ)*9/32 ≤
      ∑ φ, if 16*B < cost φ then 0 else pr φ := by
  have work := orientation_cost e hT hv hU.translated fixed pairFee blockFee B cost perDraw budget
  rw [Nat.mul_comm _ B] at work
  exact SearchTimeout.bounded_search (Ω := Draw k n) (fun φ => ∃ i ∈ selected L e U φ, p ∈ W L U i + Z L U i) (fun φ => 16*B < cost φ)
    cost B hB pr (selected_contains_half e hU hp hk) work (fun _ h => h) nn (fun φ hit => trial φ hit)

end CVP.Recombination
