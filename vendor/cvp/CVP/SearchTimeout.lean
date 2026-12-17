module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # One conditional block attempt under the budget of the good orientation -/

public section
namespace CVP.SearchTimeout

open Finset
open scoped Classical

theorem bounded_search {Ω : Type*} [Fintype Ω] (win timeout : Ω → Prop)
    [DecidablePred win] [DecidablePred timeout] (f : Ω → ℕ) (B : ℕ) (hB : 0 < B)
    (p : Ω → ℝ)
    (hwin : 2 * (univ.filter win).card ≥ Fintype.card Ω)
    (hsum : ∑ ω, f ω ≤ B * Fintype.card Ω)
    (hto : ∀ ω, timeout ω → 16 * B < f ω)
    (hp0 : ∀ ω, 0 ≤ p ω)
    (hpw : ∀ ω, win ω → 11 / 16 ≤ p ω) :
    (Fintype.card Ω : ℝ) * 9 / 32 ≤ ∑ ω, if timeout ω then 0 else p ω := by
  -- few timeouts, since each costs more than 16B
  have h1 : ∑ ω ∈ univ.filter timeout, 16 * B ≤ ∑ ω ∈ univ.filter timeout, f ω :=
    sum_le_sum (fun ω hω => (hto ω (mem_filter.mp hω).2).le)
  have h2 : ∑ ω ∈ univ.filter timeout, f ω ≤ ∑ ω, f ω :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  rw [sum_const, nsmul_eq_mul, Nat.cast_id] at h1
  have hT : 16 * (univ.filter timeout).card ≤ Fintype.card Ω := by
    by_contra h
    push Not at h
    nlinarith [hB, h, h1, h2, hsum]
  -- wins ⊆ (wins without timeout) ∪ timeouts
  have hsub : univ.filter win ⊆
      univ.filter (fun ω => win ω ∧ ¬ timeout ω) ∪ univ.filter timeout := by
    intro ω hω
    rw [mem_filter] at hω
    rw [mem_union, mem_filter, mem_filter]
    by_cases ht : timeout ω
    · exact Or.inr ⟨mem_univ _, ht⟩
    · exact Or.inl ⟨mem_univ _, hω.2, ht⟩
  have hcard : (univ.filter win).card ≤
      (univ.filter (fun ω => win ω ∧ ¬ timeout ω)).card + (univ.filter timeout).card :=
    (card_le_card hsub).trans (card_union_le _ _)
  -- pointwise lower bound on the summand
  have hg : ∀ ω, (if win ω ∧ ¬ timeout ω then (11 / 16 : ℝ) else 0)
      ≤ if timeout ω then 0 else p ω := by
    intro ω
    by_cases ht : timeout ω
    · simp [ht]
    · by_cases hw : win ω
      · rw [ite_eq_left ⟨hw, ht⟩, ite_eq_right ht]
        exact hpw ω hw
      · rw [ite_eq_right (fun h => hw h.1), ite_eq_right ht]
        exact hp0 ω
  -- Cast the counting facts to ℝ and combine
  have hW' : (Fintype.card Ω : ℝ) ≤ 2 * ((univ.filter win).card : ℝ) := by
    exact_mod_cast hwin
  have hT' : 16 * ((univ.filter timeout).card : ℝ) ≤ Fintype.card Ω := by
    exact_mod_cast hT
  have hc' : ((univ.filter win).card : ℝ) ≤
      ((univ.filter (fun ω => win ω ∧ ¬ timeout ω)).card : ℝ)
        + ((univ.filter timeout).card : ℝ) := by
    exact_mod_cast hcard
  have hN : (0 : ℝ) ≤ Fintype.card Ω := Nat.cast_nonneg _
  calc (Fintype.card Ω : ℝ) * 9 / 32
      ≤ 11 / 16 * ((univ.filter (fun ω => win ω ∧ ¬ timeout ω)).card : ℝ) := by
        linarith
    _ = ∑ ω, (if win ω ∧ ¬ timeout ω then (11 / 16 : ℝ) else 0) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        ring
    _ ≤ ∑ ω, if timeout ω then 0 else p ω := sum_le_sum (fun ω _ => hg ω)

end CVP.SearchTimeout
