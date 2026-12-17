/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.RAM.Compat

/-!
# Input space for long tables

A tagged bit cell costs its address length plus at most three bits. This
retains linear dependence on the number of rows up to logarithmic factors.
The same execution law is used when the fuel is enlarged after halting.
-/

@[expose] public section

namespace CVPBase.RAM
open CVPMachine.Algorithm

/-- The bound includes the length cell at address zero. -/
theorem space_loadBits (x : List Bool) :
    space (loadBits x) ≤ (x.length + 1) * (x.length.size + 3) := by
  classical
  have cell (a : ℕ) (ha : a ∈ Finset.range (x.length + 1)) :
      addressBits a + bits (loadBits x a) + 1 ≤ x.length.size + 3 := by
    obtain _ | i := a
    · rw [loadBits_header]
      change 0 + x.length.size + 1 ≤ _
      omega
    · have hi : i + 1 ≤ x.length := by simpa using Finset.mem_range.mp ha
      have ha' : addressBits (i + 1) ≤ x.length.size := Nat.size_le_size hi
      have h := loadBits_bit x ⟨i, hi⟩
      rw [show 1 + (⟨i, hi⟩ : Fin x.length).val = i + 1 by simp [Nat.add_comm]] at h
      have hw : bits (loadBits x (i + 1)) ≤ 2 := by rw [h]; split <;> decide
      exact (Nat.add_le_add_right (Nat.add_le_add ha' hw) 1)
  change (loadBits x).support.sum (fun a => addressBits a + bits (loadBits x a) + 1) ≤ _
  calc
    _ ≤ ∑ a ∈ Finset.range (x.length + 1),
        (addressBits a + bits (loadBits x a) + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (loadBits_support_subset x) (by intros; omega)
    _ ≤ ∑ _a ∈ Finset.range (x.length + 1), (x.length.size + 3) := Finset.sum_le_sum cell
    _ = _ := by simp

/-- If a table fits in `rows * width` bits including its headers, the row
count stays outside the polynomial in the local width. -/
theorem space_table (x : List Bool) {rows width : ℕ} (h : x.length ≤ rows * width) :
    space (loadBits x) ≤ (rows * width + 1) * (rows.size + width.size + 3) := by
  have hi : x.length.size ≤ rows.size + width.size := by
    apply Nat.size_le.mpr
    rw [pow_add]
    exact h.trans_lt ((Nat.mul_le_mul_right _ (Nat.lt_size_self rows).le).trans_lt
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self width) (by positivity)))
  exact (space_loadBits x).trans (Nat.mul_le_mul (by omega) (by omega))

/-- A single bound for every path and the original final-state distribution.
The caller supplies the *actual* time and halting proof for the small fuel. -/
theorem extend_budget (P : Program) (x : List Bool) (legal : Memory → Prop)
    {T B : ℕ} (hB : space (loadBits x) + 2 * T ≤ B)
    (h : ∀ s ∈ (execute P x T).support, s.halted = true ∧ s.time ≤ T ∧ legal s.mem) :
    EveryExecution P x B B B legal ∧ execute P x B = execute P x T := by
  have hle : T ≤ B := by omega
  have law : execute P x B = execute P x T :=
    run_fuel_independent P (init (loadBits x)) hle (fun s hs => (h s hs).1)
  refine ⟨?_, law⟩
  intro s hs
  rw [law] at hs
  obtain ⟨a, b, c, d⟩ := everyExecution_of_halt_legal_time P x T T legal h s hs
  exact ⟨a, b.trans hle, c.trans hB, d⟩

end CVPBase.RAM
