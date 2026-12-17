/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Selection.Spec
public import CVPBase.Selection.Storage

/-!
# Selecting records by exact integer keys

A caller may store its records separately, in any representation. Only
the contiguous integer keys are read here. The result is a zero-based
index into the original sequence, including duplicate occurrences.
-/

@[expose] public section

namespace CVPBase.Selection

open CVPMachine.Algorithm

variable {α β : Type*} [LinearOrder β]

/-- A caller need only account for the widest key, not the sum of their widths. -/
def maxBits : List ℤ → ℕ
  | [] => 0
  | x :: xs => max (bits x) (maxBits xs)

/-- Every entry fits the uniform width used to price the scan. -/
theorem bits_le_maxBits {y : ℤ} {ys : List ℤ} (h : y ∈ ys) : bits y ≤ maxBits ys := by
  induction ys with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · exact le_max_left ..
    · exact le_max_of_le_right (ih h')

/-- From an already placed key table, cell 11 returns the exact nonnegative index
of the first minimizing record and cell 10 returns its key. The record is a witness
in the original list. Preprocessing and record retrieval are outside the scan. -/
theorem run_by_key_exact (key : α → ℤ) (score : α → β)
    (faithful : ∀ a b, key a ≤ key b ↔ score a ≤ score b)
    (x : α) (xs : List α) (base : ℕ) (hb : 12 ≤ base) :
    let keys := (x :: xs).map key
    let w := maxBits keys
    let mem := Program.pack base keys
    ∃ t i a, run Program.host (Program.fuel xs.length) (init mem) = PMF.pure t ∧
      t.halted = true ∧ t.mem 11 = (i : ℕ) ∧ t.mem 10 = key a ∧
      (x :: xs)[i]? = some a ∧ FirstAt score (x :: xs) i ∧
      (∀ addr, 12 ≤ addr → t.mem addr = mem addr) ∧
      t.time ≤ Program.costBound base xs.length w ∧
      t.peak ≤ (xs.length + 3) * (2 * Program.widthBound 3 base xs.length w + 1) +
        2 * t.time := by
  intro keys w mem
  have allWidth : ∀ y ∈ key x :: xs.map key, bits y ≤ w := fun _ hy => bits_le_maxBits hy
  obtain ⟨t, law, halt, val, idx, frame, time, peak⟩ :=
    Program.host_correct (Program.table_pack base hb (key x) (xs.map key)) allWidth
  have footprint := Program.space_pack base hb (key x) (xs.map key) allWidth
  rw [List.length_map] at law time footprint
  have found := (firstMin_spec (key x) (xs.map key)).1
  rw [← List.map_cons, List.getElem?_map, Option.map_eq_some_iff] at found
  obtain ⟨a, ha, eq⟩ := found
  exact ⟨t, _, a, law, halt, idx, val.trans eq.symm, ha, firstAt_by_key key score faithful x xs,
    frame, time, peak.trans (Nat.add_le_add_right footprint _)⟩

/-- The lookup form of `run_by_key_exact` for callers that read the index with `Int.toNat`.
The original records and the key table refer to the same occurrence. -/
theorem run_by_key (key : α → ℤ) (score : α → β)
    (faithful : ∀ a b, key a ≤ key b ↔ score a ≤ score b)
    (x : α) (xs : List α) (base : ℕ) (hb : 12 ≤ base) :
    let keys := (x :: xs).map key
    let w := maxBits keys
    let mem := Program.pack base keys
    ∃ t, run Program.host (Program.fuel xs.length) (init mem) = PMF.pure t ∧
      t.halted = true ∧ FirstAt score (x :: xs) (t.mem 11).toNat ∧
      keys[(t.mem 11).toNat]? = some (t.mem 10) ∧ (∀ a, 12 ≤ a → t.mem a = mem a) ∧
      t.time ≤ Program.costBound base xs.length w ∧
      t.peak ≤ (xs.length + 3) * (2 * Program.widthBound 3 base xs.length w + 1) +
        2 * t.time := by
  intro keys w mem
  obtain ⟨t, i, a, law, halt, idx, val, found, first, frame, time, peak⟩ :=
    run_by_key_exact key score faithful x xs base hb
  refine ⟨t, law, halt, ?_, ?_, frame, time, peak⟩
  · rwa [idx, Int.toNat_natCast]
  · simp only [keys, idx, Int.toNat_natCast, val, List.getElem?_map, found, Option.map_some]

end CVPBase.Selection
