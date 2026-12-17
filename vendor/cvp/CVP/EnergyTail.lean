module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith

/-! # Tail bounds for discrete exponential weights -/

public section
namespace CVP.EnergyTail
open Real

/-- The tail estimate requires neither nonnegative energies nor a
nonnegative threshold, and only the ordering of the two parameters. -/
theorem energy_tail_bound {ι : Type*} (E : ι → ℝ) (a b D : ℝ)
    (h : b ≤ a) (hs : Summable (fun i => Real.exp (-b * E i))) :
    (∑' i : {i // D ≤ E i}, Real.exp (-a * E i.val)) ≤
      Real.exp (-(a-b)*D) * ∑' i, Real.exp (-b * E i) := by
  classical
  let s : Set ι := {i | D ≤ E i}
  have hle : ∀ i, s.indicator (fun j => Real.exp (-a * E j)) i ≤
      Real.exp (-(a-b)*D) * Real.exp (-b * E i) := by
    intro i
    by_cases hi : i ∈ s
    · rw [Set.indicator_of_mem hi, ← Real.exp_add, Real.exp_le_exp]
      change D ≤ E i at hi
      linarith [mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr h)]
    · rw [Set.indicator_of_notMem hi]
      exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hnn : ∀ i, 0 ≤ s.indicator (fun j => Real.exp (-a * E j)) i := by
    intro i
    by_cases hi : i ∈ s
    · rw [Set.indicator_of_mem hi]; exact (Real.exp_pos _).le
    · rw [Set.indicator_of_notMem hi]
  have hsum := hs.mul_left (Real.exp (-(a-b)*D))
  refine (tsum_subtype s (fun i => Real.exp (-a * E i))).trans_le ?_
  rw [← tsum_mul_left]
  exact (Summable.of_nonneg_of_le hnn hle hsum).tsum_le_tsum hle hsum

theorem energy_tail {ι : Type*} (E : ι → ℝ) (hE : ∀ i, 0 ≤ E i)
    (a b D : ℝ) (h : b ≤ a)
    (hs : Summable (fun i => Real.exp (-b * E i))) :
    Summable (fun i => Real.exp (-a * E i)) ∧
    (∑' i : {i // D ≤ E i}, Real.exp (-a * E i.val)) ≤
      Real.exp (-(a-b)*D) * ∑' i, Real.exp (-b * E i) := by
  refine ⟨?_, energy_tail_bound E a b D h hs⟩
  refine Summable.of_nonneg_of_le (fun i => (Real.exp_pos _).le) ?_ hs
  intro i
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (hE i))

end CVP.EnergyTail
