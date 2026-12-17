/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Arithmetic.RowsLoop
public import CVPBase.Selection.ScoreFrame

/-!
# Appending a computed squared distance

The scorer receives a matrix, target, and vector at the addresses in cells 8–13.
Cell 17 points at the next table entry. The first 28 instructions compute
the score, and the last instruction stores it. The postcondition exposes
the new table prefix and preserves the read-only inputs during the call.
A subsequent cursor update is a separate instruction. If the caller needs
the inputs to survive it, they must also avoid the cursor cell itself.
-/

@[expose] public section

namespace CVPBase.Selection.AppendScore

open CVPMachine.Algorithm CVPBase.RAM CVPBase.Distance
open CVPBase.Selection.Program (ScoresAt)

variable {m n e base g v : ℕ} {A : Fin m → Fin n → ℤ} {u : Fin m → ℤ}
  {z : Fin n → ℤ} {l : Rows.Layout} {xs : List ℤ} {P : Program}

/-- The store consumes the actual result register of the matrix program. -/
def code (entry : ℕ) : Program := Rows.code entry ++ [.store 17 14]

/-- The number of columns, rows and previously written entries do not
affect the length of the program text. -/
@[simp] theorem length_code (entry : ℕ) : (code entry).length = 29 := rfl

/-- Common rate for the computation and the store. The pointer is
charged by its absolute address width, even after a long prefix. -/
def rate (entry : ℕ) (layout : Rows.Layout) (rows cols dataBits coeffBits dst : ℕ) : ℕ :=
  max (Row.rate (Rows.width entry layout rows cols dataBits coeffBits))
    (10 + dst.size + (rows.size + 2 * (cols.size + (dataBits + coeffBits) + 1)))

/-- The caller keeps control of its table cursor, including when the
destination initially holds a different nonzero score. -/
structure Destination (mem : Memory) (addr : ℕ) (prior : List ℤ)
    (layout : Rows.Layout) (rows cols : ℕ) : Prop where
  /-- The entire table is above the registers and the output pointer. -/
  low : 18 ≤ addr
  /-- Previously written scores in their original order. -/
  priorScores : ScoresAt mem addr prior
  /-- Exact nonnegative pointer, so a negative value cannot collapse to zero. -/
  pointer : mem 17 = ↑(addr + prior.length)
  /-- The new entry cannot overwrite any part of the three input arrays. -/
  safe : layout.Avoids rows cols (addr + prior.length)

/-- A single output memory satisfies all of the frame and data predicates. -/
structure Result (before after : Memory) (addr : ℕ) (prior : List ℤ) (value : ℤ)
    (layout : Rows.Layout) (matrix : Fin m → Fin n → ℤ) (target : Fin m → ℤ)
    (coeff : Fin n → ℤ) : Prop where
  /-- Directly consumable by the scan or another append. -/
  table : ScoresAt after addr (prior ++ [value])
  /-- Live operands remain available for another matrix evaluation. -/
  data : Rows.Data after layout matrix target coeff
  /-- The computed score also survives in the result register. -/
  score : after 14 = value
  /-- Outside the scratch registers only the destination can have changed. -/
  frame : ∀ a, 17 ≤ a → a ≠ addr + prior.length → after a = before a

/-- Append the result of this run. The same path witnesses computation and write,
and the write bound names the first address past the new table entry. -/
theorem path_run {mem : Memory} (place : Structured.At P e (code e))
    (h : Rows.Header mem l m n) (d : Rows.Data mem l A u z)
    (dst : Destination mem base xs l m n)
    (ha : ∀ i j, bits (A i j) ≤ g) (hz : ∀ j, bits (z j) ≤ v) (hu : ∀ i, bits (u i) ≤ g) :
    ∃ out, Path P (base + xs.length + 1) (rate e l m n g v (base + xs.length))
      e mem (e + 29) out (Rows.steps m n + 1) ∧
      Result mem out base xs (intSquared A u z) l A u z := by
  unfold code at place
  obtain ⟨r, call, score⟩ := Rows.path_run place.left h d ha hz hu
  have low := dst.low
  have prior := dst.priorScores.keep_of_path (by omega) call
  have inst : P[e + 28]? = some (.store 17 14) := place.right 0 (by decide)
  have ptr := (call.frame (le_refl 17)).trans dst.pointer
  obtain ⟨write, table, keep⟩ := prior.store_next_preserving inst ptr score
    (Nat.lt_succ_self _) (d.keep call) dst.safe
  have fee : 1 + addressBits 17 + addressBits 14 + (base + xs.length).size +
      bits (intSquared A u z) ≤ rate e l m n g v (base + xs.length) :=
    le_max_of_le_right (Nat.add_le_add_left (intSquared_size A u z ha hu hz) _)
  have path := (call.widen (show 17 ≤ base + xs.length + 1 by omega)).mono_rate
    (show _ ≤ rate e l m n g v (base + xs.length) from le_max_left ..)
  refine ⟨_, path.seq (write.mono_rate fee), table, keep, ?_, ?_⟩
  · rw [Finsupp.update_apply, ite_eq_right (by omega), score]
  · intro a ha' hne
    rw [Finsupp.update_apply, ite_eq_right hne, call.frame ha']

/-- A matrix evaluation and its append, with time and peak measured from
the same live caller state. -/
theorem embedded {s : State} (place : Structured.At P s.pc (code s.pc))
    (live : s.halted = false) (well : WellFormed s)
    (h : Rows.Header s.mem l m n) (d : Rows.Data s.mem l A u z)
    (dst : Destination s.mem base xs l m n)
    (ha : ∀ i j, bits (A i j) ≤ g) (hz : ∀ j, bits (z j) ≤ v) (hu : ∀ i, bits (u i) ≤ g) :
    let k := Rows.steps m n + 1
    ∃ t, run P k s = PMF.pure t ∧ t.pc = s.pc + 29 ∧ t.halted = false ∧
      Result s.mem t.mem base xs (intSquared A u z) l A u z ∧
      t.time ≤ s.time + k * rate s.pc l m n g v (base + xs.length) ∧
      t.peak ≤ s.peak + 2 * (t.time - s.time) := by
  obtain ⟨out, path, result⟩ := path_run place h d dst ha hz hu
  obtain ⟨t, law, pc, mem, halt, time⟩ := path.run_eq s rfl rfl live
  exact ⟨t, law, pc, halt, mem.symm ▸ result, time,
    peak_le_initial_plus_twice_elapsed P _ s t well (by rw [law]; simp)⟩

end CVPBase.Selection.AppendScore
