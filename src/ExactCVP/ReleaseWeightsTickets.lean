import ExactCVP.ReleaseWeightsPrograms

/-!
# Cumulative intervals for the executable ticket scan

The half-open interval for an entry has length exactly its integer weight.
All statements in this file allow zero weights, even an empty ticket type.
-/

namespace CVPRelease.Weights

open Finset

variable {N : ℕ}

theorem total_eq_sum (A : Fin N → ℕ) : total A = ∑ i, A i := by
  induction N with
  | zero => simp [total]
  | succ n ih => rw [total, Fin.sum_univ_succ, ih]

/-- Mass strictly before an index. -/
def prefixMass (A : Fin N → ℕ) (i : Fin N) : ℕ :=
  ∑ j, if j < i then A j else 0

/-- Mass through an index, including its own weight. -/
def cumulative (A : Fin N → ℕ) (i : Fin N) : ℕ := prefixMass A i + A i

theorem cumulative_eq_sum (A : Fin N → ℕ) (i : Fin N) :
    cumulative A i = ∑ j, if j ≤ i then A j else 0 := by
  unfold cumulative prefixMass
  calc
    _ = (∑ j, if j < i then A j else 0) + ∑ j, if j = i then A j else 0 := by
      simp
    _ = _ := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      rcases lt_trichotomy j i with h | h | h
      · simp [h, h.ne, h.le]
      · simp [h]
      · simp [h.not_ge, h.not_gt, h.ne']

theorem cumulative_le_total (A : Fin N → ℕ) (i : Fin N) : cumulative A i ≤ total A := by
  rw [total_eq_sum, cumulative_eq_sum]
  apply sum_le_sum
  intro j _
  split <;> simp

theorem cumulative_le_prefix (A : Fin N → ℕ) {i j : Fin N} (h : i < j) :
    cumulative A i ≤ prefixMass A j := by
  rw [cumulative_eq_sum, prefixMass]
  apply sum_le_sum
  intro k _
  by_cases hk : k ≤ i
  · simp [hk, hk.trans_lt h]
  · simp [hk]

theorem prefix_zero (A : Fin (N + 1) → ℕ) : prefixMass A 0 = 0 := by
  simp [prefixMass]

theorem prefix_succ (A : Fin (N + 1) → ℕ) (i : Fin N) :
    prefixMass A i.succ = A 0 + prefixMass (fun j => A j.succ) i := by
  unfold prefixMass
  rw [Fin.sum_univ_succ]
  simp [Fin.succ_pos]

/-- Correctness with an arbitrary offset, including the recursive calls after
passing a plateau. -/
theorem scan_eq_iff (A : Fin N → ℕ) (base t : ℕ)
    (lo : base ≤ t) (hi : t < base + total A) (i : Fin N) :
    scan A base t lo hi = i ↔ base + prefixMass A i ≤ t ∧ t < base + cumulative A i := by
  induction N generalizing base with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [scan, cumulative, prefix_zero]
      split
      · simp_all only [add_zero, zero_add, and_self]
      · simp_all only [add_zero, zero_add, Fin.succ_ne_zero, and_false]
    | succ i =>
      rw [scan, cumulative, prefix_succ]
      split
      · have hne := (Fin.succ_ne_zero i).symm
        constructor
        · intro he
          exact (hne he).elim
        · intro h
          exfalso
          omega
      · rw [Fin.succ_inj, ih, cumulative]
        simp [Nat.add_assoc]

/-- Ticket intervals use a weak left endpoint and a strict right endpoint. -/
theorem ticket_eq_iff (A : Fin N → ℕ) (t : Fin (total A)) (i : Fin N) :
    ticket A t = i ↔ prefixMass A i ≤ t.val ∧ t.val < cumulative A i := by
  rw [ticket, scan_eq_iff, zero_add, zero_add]

/-- The scan selects the least index whose inclusive sum strictly exceeds the ticket. -/
theorem ticket_isLeast (A : Fin N → ℕ) (t : Fin (total A)) :
    IsLeast {i | t.val < cumulative A i} (ticket A t) := by
  have ht := (ticket_eq_iff A t _).mp rfl
  refine ⟨ht.2, ?_⟩
  intro j hj
  exact le_of_not_gt fun h => (not_lt_of_ge ((cumulative_le_prefix A h).trans ht.1)) hj

/-- Translation by the left endpoint counts the fiber even for an empty interval. -/
theorem ticket_fiber_card (A : Fin N → ℕ) (i : Fin N) :
    #{t : Fin (total A) | ticket A t = i} = A i := by
  have bound := cumulative_le_total A i
  unfold cumulative at bound
  let shift (j : Fin (A i)) : Fin (total A) := ⟨prefixMass A i + j.val, by omega⟩
  suffices #(univ : Finset (Fin (A i))) = #{t : Fin (total A) | ticket A t = i} by
    simpa using this.symm
  refine card_bij (fun j _ => shift j) ?_ ?_ ?_
  · intro j _
    rw [mem_filter, ticket_eq_iff]
    exact ⟨mem_univ _, Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt _⟩
  · intro j _ k _ hjk
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val hjk))
  · intro t ht
    rw [mem_filter, ticket_eq_iff, cumulative] at ht
    refine ⟨⟨t.val - prefixMass A i, by omega⟩, mem_univ _, Fin.ext ?_⟩
    exact Nat.add_sub_of_le ht.2.1

/-- Counting tickets pushes the uniform sum to the weighted sum. -/
theorem sum_ticket (A : Fin N → ℕ) (f : Fin N → ℝ) :
    ∑ t, f (ticket A t) = ∑ i, (A i : ℝ) * f i := by
  rw [← sum_fiberwise univ (ticket A) (fun t => f (ticket A t))]
  apply sum_congr rfl
  intro i _
  calc
    _ = ∑ t : Fin (total A) with ticket A t = i, f i := by
      apply sum_congr rfl
      intro t ht
      rw [(mem_filter.mp ht).2]
    _ = _ := by rw [sum_const, ticket_fiber_card, nsmul_eq_mul]

end CVPRelease.Weights
