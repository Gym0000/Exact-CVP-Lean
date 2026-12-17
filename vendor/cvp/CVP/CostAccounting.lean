module

public import CVP.SelectedCost
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

public section

open Finset

namespace CVP.CostAccounting

variable {Ω Y ι : Type*} [Fintype Ω] [Fintype Y]

/-- Total cost bound via the double-counting hypothesis on `choose`. -/
theorem total_cost_le
    (I : Finset ι) (choose : Ω × Y → Finset ι)
    (hchoose : ∀ c : ι → ℕ,
      (∑ z : Ω × Y, ∑ i ∈ choose z, c i) = Fintype.card Ω * ∑ i ∈ I, c i)
    (fixed perPair perBlock : ℕ) (pairs blocks : ι → ℕ)
    (f : Ω × Y → ℕ)
    (hf : ∀ z, f z ≤ fixed + perPair * (∑ i ∈ choose z, pairs i)
                      + perBlock * (∑ i ∈ choose z, blocks i)) :
    (∑ z, f z) ≤ Fintype.card (Ω × Y) * fixed
      + Fintype.card Ω * (perPair * (∑ i ∈ I, pairs i)
                          + perBlock * (∑ i ∈ I, blocks i)) := by
  calc (∑ z, f z)
      ≤ ∑ z, (fixed + perPair * (∑ i ∈ choose z, pairs i)
                + perBlock * (∑ i ∈ choose z, blocks i)) :=
        Finset.sum_le_sum (fun z _ => hf z)
    _ = Fintype.card (Ω × Y) * fixed
          + Fintype.card Ω * (perPair * (∑ i ∈ I, pairs i)
                              + perBlock * (∑ i ∈ I, blocks i)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, Nat.cast_id, ← Finset.mul_sum, hchoose]
        ring

/-- Per-`Y` budget condition implies the global budget bound. -/
theorem total_bound_le_budget
    (fixed perPair perBlock sumPairs sumBlocks B : ℕ)
    (h : Fintype.card Y * fixed + perPair * sumPairs + perBlock * sumBlocks
          ≤ Fintype.card Y * B) :
    Fintype.card (Ω × Y) * fixed
        + Fintype.card Ω * (perPair * sumPairs + perBlock * sumBlocks)
      ≤ Fintype.card (Ω × Y) * B := by
  rw [Fintype.card_prod]
  calc Fintype.card Ω * Fintype.card Y * fixed
          + Fintype.card Ω * (perPair * sumPairs + perBlock * sumBlocks)
        = Fintype.card Ω * (Fintype.card Y * fixed + perPair * sumPairs
            + perBlock * sumBlocks) := by ring
    _ ≤ Fintype.card Ω * (Fintype.card Y * B) := by gcongr
    _ = Fintype.card Ω * Fintype.card Y * B := by ring

/-- Combined statement. -/
theorem total_cost_le_budget
    (I : Finset ι) (choose : Ω × Y → Finset ι)
    (hchoose : ∀ c : ι → ℕ,
      (∑ z : Ω × Y, ∑ i ∈ choose z, c i) = Fintype.card Ω * ∑ i ∈ I, c i)
    (fixed perPair perBlock B : ℕ) (pairs blocks : ι → ℕ)
    (f : Ω × Y → ℕ)
    (hf : ∀ z, f z ≤ fixed + perPair * (∑ i ∈ choose z, pairs i)
                      + perBlock * (∑ i ∈ choose z, blocks i))
    (hB : Fintype.card Y * fixed + perPair * (∑ i ∈ I, pairs i)
            + perBlock * (∑ i ∈ I, blocks i) ≤ Fintype.card Y * B) :
    (∑ z, f z) ≤ Fintype.card (Ω × Y) * B :=
  le_trans
    (total_cost_le I choose hchoose fixed perPair perBlock pairs blocks f hf)
    (total_bound_le_budget (Ω := Ω) fixed perPair perBlock
      (∑ i ∈ I, pairs i) (∑ i ∈ I, blocks i) B hB)

end CVP.CostAccounting
