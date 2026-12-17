/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Selection.BatchSetup

/-! # Advancing the score and candidate cursors after a store -/

@[expose] public section

namespace CVPBase.Selection.Batch

open CVPMachine.Algorithm CVPBase.RAM CVPBase.Distance

/-- Advance by one score and one vector, decrement the remaining count and
return to the loop test. With zero columns the coefficient address stays fixed. -/
theorem advance {P : Program} {mem : Memory} {l : Rows.Layout}
    {e m n base count pos left g v w : ℕ} (place : Structured.At P e (producer e))
    (h : Ready mem l m n base count pos (left + 1))
    (f : Bounds e l m n (base + count) (left + 1) g v w)
    (hpos : pos + (left + 1) = base + count) :
    ∃ r, Path P 30 (Row.rate w) (e + 41) mem (e + 4) r 4 ∧
      Ready r (shift l n) m n base count (pos + 1) left := by
  have hp := (Nat.size_le_size (by omega : pos ≤ base + count)).trans f.table
  have hl := (Nat.size_le_size (by omega : left + 1 ≤ base + count)).trans f.table
  have hu : 1 ≤ w := (Nat.size_le_size (by omega : 1 ≤ base + count)).trans f.table
  have endAddr : (l.coeff + n).size ≤ w := by
    have hi := f.current
    unfold Rows.width Row.width at hi
    omega
  have hc := (Nat.size_le_size (Nat.le_add_right l.coeff n)).trans endAddr
  have hn := (Nat.size_le_size (Nat.le_add_left n l.coeff)).trans endAddr
  let a := mem.update 17 ((pos : ℤ) + 1)
  let b := a.update 22 ((l.coeff : ℤ) + n)
  let r := b.update 24 (↑left)
  have cursor : Path P 30 (Row.rate w) (e + 41) mem (e + 42) a 1 :=
    add_reg (fetch place 41 (.add 17 17 28) rfl) (by decide) le_rfl
      (by decide) (by decide) h.cursor h.one hp hu
  have coeff : Path P 30 (Row.rate w) (e + 42) a (e + 43) b 1 :=
    add_reg (fetch place 42 (.add 22 22 19) rfl) (by decide) le_rfl
      (by decide) (by decide)
      (by simp [a, Finsupp.update_apply, h.coeff] : a 22 = ↑l.coeff)
      (by simp [a, Finsupp.update_apply, h.cols] : a 19 = ↑n) hc hn
  have remaining : b 24 = ↑(left + 1) := by simp [b, a, Finsupp.update_apply, h.remaining]
  have unit : b 28 = 1 := by simp [b, a, Finsupp.update_apply, h.one]
  have dec : Path P 30 (Row.rate w) (e + 43) b (e + 44) r 1 := by
    refine .one (fetch place 43 (.sub 24 24 28) rfl) rfl ?_ ?_
    · simp [CVPMachine.RAM.Instr.exec, remaining, unit, r]
    · change 16 + bits (b 24) + bits (b 28) ≤ Row.rate w
      rw [remaining, unit]
      change 16 + (left + 1).size + 1 ≤ Row.rate w
      unfold Row.rate
      omega
  have back := jump place 44 4 rfl (by decide) (mem := r)
    (by simp [r, Finsupp.update_apply, unit]) f.code
  refine ⟨r, ((cursor.seq coeff).seq dec).seq back,
    ⟨⟨h.low, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
  all_goals simp [r, b, a, Finsupp.update_apply, shift, h.rows, h.cols, h.matrix,
    h.target, h.stride, h.table, h.length, h.one, h.zero]

end CVPBase.Selection.Batch
