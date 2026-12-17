module

public import CVP.SearchPrice
public import CVP.SplitLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Charging the explicitly sampled, rounded rectangles and cutting off the run -/

public section
noncomputable section
namespace CVP.Recombination
open SameCode MoveGeometry Parameters Finset BinaryFiber Sumset CompatibleBuckets
open scoped Classical Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]
  {L : AddSubgroup E} {U V S : Finset E} {p u v : E} {D a ρ δ : ℝ} {c : Schedule} {n : ℕ}

/-- The average is over a fresh binary matrix and one common offset.
The input price pays only for actually matched ordered pairs and rounded
blocks of selected groups. Costs and success may be correlated. -/
theorem dense_success (sched : Fits c ρ δ) (B : (Fin n → ℤ) →+ E) (hB : B.range = L)
    (coord : L ≃+ (Fin n → ℤ)) (e : Endpoints L U V D a)
    (hu : ParityTable L u U) (hv : ParityTable L v V) (hp : p ∈ U)
    (cell : ∀ x ∈ U, Cell L 3 x) (short : ShortCover L a (2^hot c n) S) (ha : 0 ≤ a)
    (len : #U ≤ 2^limit n) (len' : #V ≤ 2^limit n)
    (dense : 2^n < #U * #V * 2^hot c n)
    (side : (perimeter U:ℝ) * #V ≤ 2*(3:ℝ)^((n:ℝ)/2)*(2:ℝ)^hot c n*#U)
    {t : ℝ} (ht : theta c ≤ t)
    {C fixed pairFee blockFee : ℕ} (hC : 0 < C)
    (fixedBound : fixed ≤ C*(#U + #V)) (pairBound : pairFee ≤ C)
    (blockBound : (blockFee:ℝ) ≤ C * ((2^block n:ℕ):ℝ)^((3:ℝ) - t))
    (cost : Draw (Nat.log 2 #U) n → ℕ) (pr : Draw (Nat.log 2 #U) n → ℝ)
    (price : ∀ φ, let f := lookupKey coord u φ
      cost φ ≤ fixed + pairFee * (∑ c ∈ active U f, #(U.filter fun x => f x = c) *
        #(U.filter fun y => f y + φ.2 = c)) +
        blockFee * (∑ i ∈ selected L coord U φ, triples L U (2^block n) #V i))
    (nn : ∀ φ, 0 ≤ pr φ) (trial : ∀ φ, covers coord U p φ → 11/16 ≤ pr φ) :
    let budget := 16*C*2^(n-hot c n)
    (∑ φ, cost φ) ≤ Fintype.card (Draw (Nat.log 2 #U) n) * budget ∧
      (Fintype.card (Draw (Nat.log 2 #U) n):ℝ) * (1/4:ℝ) ≤
        ∑ φ, if 16*budget < cost φ then 0 else pr φ := by
  intro budget
  let k := Nat.log 2 #U
  have limitLe : 2^limit n ≤ (2:ℕ)^(n-hot c n) :=
    Nat.pow_le_pow_right (by decide) (by have := (sched.integer n).padded; omega)
  have agg := full_block_price sched B hB e hu.translated hv.translated cell short ha
    len dense side ht
  have re : (2:ℝ)^(n-hot c n) = ((2^(n-hot c n):ℕ):ℝ) := by push_cast; rfl
  dsimp only at agg
  rw [re] at agg
  obtain ⟨lo,_,pay⟩ := total_fee_bound_log _ _ _ _ _ _ _ _ _ (card_pos.mpr ⟨_,hp⟩)
    (len.trans limitLe) (len'.trans limitLe) fixedBound pairBound blockBound agg
  have work : (∑ φ, cost φ) ≤ Fintype.card (Draw k n) * budget := by
    refine CostAccounting.total_cost_le_budget (labels L U) (selected L coord U)
      (selected_sum coord U) fixed pairFee blockFee budget (fun i => #(group L U i))
      (triples L U (2^block n) #V) cost ?_ ?_
    · intro φ
      have h := price φ
      dsimp only at h
      rw [lookup_count coord φ hu.translated] at h
      exact h
    · rw [group_count, show Fintype.card (Fin k → Bit) = 2^k by simp [Bit,ZMod.card]]
      exact pay
  refine ⟨work, ?_⟩
  rw [Nat.mul_comm _ budget] at work
  have pos : 0 < budget := by unfold budget; positivity
  have good := SearchTimeout.bounded_search (Ω := Draw k n)
    (fun φ => ∃ i ∈ selected L coord U φ, p ∈ W L U i + Z L U i)
    (fun φ => 16*budget < cost φ) cost budget pos pr (selected_contains_half coord hu hp lo)
    work (fun _ h => h) nn (fun φ hit => trial φ hit)
  refine le_trans ?_ good
  change (Fintype.card (Draw k n):ℝ) * (1/4:ℝ) ≤ _
  linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card (Draw k n))]

end CVP.Recombination
