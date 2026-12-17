/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Selection.ByKey

/-!
# Ties and success probabilities

A table is supplied by the caller. Reading the original record at the
reported index is a mathematical observation of the scan, not a RAM copy.
-/

@[expose] public section

namespace CVPBase.Selection
open CVPMachine.Algorithm
variable {α β : Type*} [LinearOrder β]

/-- The law of the input record named by the index in register 11,
with a missing observation for a nonhalting or out-of-range result. -/
noncomputable def observe (key : α → ℤ) (base : ℕ) (table : α × List α) :
    PMF (Option α) :=
  let rows := table.1 :: table.2
  let m := Program.pack base (rows.map key)
  (run Program.host (Program.fuel table.2.length) (init m)).map fun s =>
    if s.halted then rows[(s.mem 11).toNat]? else none

/-- The distribution of the table is arbitrary. No independence assumption
is made about its length or the entries, or about their generation. -/
theorem success_eq_hit (key : α → ℤ) (score : α → β)
    (faithful : ∀ x y, key x ≤ key y ↔ score x ≤ score y)
    (μ : PMF (α × List α)) (base : ℕ) (hb : 12 ≤ base) :
    (μ.bind (observe key base)).toOuterMeasure
        {o | ∃ z, o = some z ∧ ∀ y, score z ≤ score y} =
    μ.toOuterMeasure {q | ∃ z ∈ q.1 :: q.2, ∀ y, score z ≤ score y} := by
  classical
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply μ]
  apply tsum_congr
  rintro ⟨a, tail⟩
  obtain ⟨t, law, halt, first, _⟩ := run_by_key key score faithful a tail base hb
  simp only [observe, PMF.toOuterMeasure_map_apply, law, PMF.toOuterMeasure_pure_apply,
    Set.mem_preimage, Set.mem_ofPred_eq, halt, ↓reduceIte, first.hit_iff]
  simp [Set.indicator]

end CVPBase.Selection
