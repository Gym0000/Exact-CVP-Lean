module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

/-! # Total work over all matrix and offset choices -/

@[expose] public section

open Finset
open scoped BigOperators

namespace CVP.FiniteAveraging

variable {Ω Y ι : Type*} [DecidableEq Y]
variable (I : Finset ι) (f : Ω → ι → Y) (cost : ι → ℕ)

def chosen (z : Ω × Y) : Finset ι :=
  I.filter fun i => f z.1 i = z.2

def selectedCost (z : Ω × Y) : ℕ :=
  ∑ i ∈ chosen I f z, cost i

variable [Fintype Ω] [Fintype Y]

theorem sum_chosen :
    (∑ z : Ω × Y, ∑ i ∈ chosen I f z, cost i) =
      Fintype.card Ω * ∑ i ∈ I, cost i := by
  rw [Fintype.sum_prod_type]
  simp only [chosen, Finset.sum_filter]
  calc
    _ = ∑ _ω : Ω, ∑ i ∈ I, cost i := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      -- Exactly one label contributes, namely f ω i.
      simp
    _ = _ := by simp

def bad (B : ℕ) : Finset (Ω × Y) :=
  Finset.univ.filter fun z =>
    0 < selectedCost I f cost z ∧ B < selectedCost I f cost z

theorem bad_card_mul_le (B : ℕ) :
    (bad I f cost B).card * B ≤
      Fintype.card Ω * ∑ i ∈ I, cost i := by
  calc
    _ = ∑ _z ∈ bad I f cost B, B := by simp
    _ ≤ ∑ z ∈ bad I f cost B, selectedCost I f cost z := by
      apply Finset.sum_le_sum
      intro z hz
      exact (Finset.mem_filter.mp hz).2.2.le
    _ ≤ ∑ z : Ω × Y, selectedCost I f cost z := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.subset_univ _
      · intro z _ _
        exact Nat.zero_le _
    _ = _ := by
      exact sum_chosen I f cost

end CVP.FiniteAveraging
