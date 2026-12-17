module

public import CVP.SlotPrefix
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

public section
noncomputable section

open scoped BigOperators

namespace CVP.SlotPrefix

variable {n : ℕ}

/-- All slots of a prescribed finite set survive the independent prefix mask. -/
theorem sum_mask (p : ℝ) (s : Finset (Fin n)) :
    (∑ a : Fin n → Bool,
      if ∀ i ∈ s, a i = true then w p a else 0) = p ^ s.card := by
  classical
  let f : Fin n → Bool → ℝ := fun i b =>
    if b then p else if i ∈ s then 0 else 1 - p
  have hBool : (Finset.univ : Finset Bool) = {true, false} := by
    decide
  have hfilter : Finset.univ.filter (fun i => i ∈ s) = s := by
    ext i
    simp
  calc
    _ = ∑ a : Fin n → Bool, ∏ i, f i (a i) := by
      refine Finset.sum_congr rfl ?_
      intro a _
      by_cases h : ∀ i ∈ s, a i = true
      · rw [ite_eq_left h]
        unfold w
        refine Finset.prod_congr rfl ?_
        intro i _
        by_cases hi : i ∈ s
        · simp [f, h i hi]
        · simp [f, hi]
      · rw [ite_eq_right h]
        push Not at h
        obtain ⟨i, hi, hai⟩ := h
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [f, hi, hai]
    _ = ∏ i, ∑ b : Bool, f i b := by
      rw [Fintype.prod_sum]
    _ = ∏ i : Fin n, (if i ∈ s then p else 1) := by
      refine Finset.prod_congr rfl ?_
      intro i _
      by_cases hi : i ∈ s
      · simp [hBool, f, hi]
      · simp [hBool, f, hi]
    _ = p ^ s.card := by
      rw [← Finset.prod_filter, hfilter, Finset.prod_const]

end CVP.SlotPrefix
