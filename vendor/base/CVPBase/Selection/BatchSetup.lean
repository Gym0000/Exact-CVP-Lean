/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Selection.Batch

/-! # Starting the candidate loop and preparing a call with six register copies -/

@[expose] public section

namespace CVPBase.Selection.Batch

open CVPMachine.Algorithm CVPBase.RAM CVPBase.Distance

variable {P : Program} {e m n base count g v w limit left pos : ℕ} {l : Rows.Layout}
  {mem mem' : Memory}

/-- The scorer and its store may only touch memory outside the loop control registers. -/
theorem Ready.keep (h : Ready mem l m n base count pos left)
    (same : ∀ i, 17 ≤ i → i < 30 → mem' i = mem i) :
    Ready mem' l m n base count pos left := by
  refine ⟨⟨h.low, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  all_goals rw [same _ (by decide) (by decide)]
  all_goals first | exact h.rows | exact h.cols | exact h.matrix | exact h.target
                  | exact h.coeff | exact h.stride | exact h.table | exact h.length
                  | exact h.cursor | exact h.remaining | exact h.one | exact h.zero

/-- Direct additions below address 30 cost at most 16 plus the two operand widths. -/
theorem add_reg {pc d i j : ℕ} {x y : ℤ}
    (op : P[pc]? = some (.add d i j)) (hd : d < limit) (hl : limit ≤ 30)
    (hi : i < 30) (hj : j < 30)
    (a : mem i = x) (b : mem j = y) (hx : bits x ≤ w) (hy : bits y ≤ w) :
    Path P limit (Row.rate w) pc mem (pc + 1) (mem.update d (x + y)) 1 :=
  Path.add_reg op hd hl hi hj (by decide) a b hx hy (Nat.le_add_right ..)

/-- Cell 29 provides the zero operand for every header copy. -/
theorem copy {pc d i : ℕ} {x : ℕ} (op : P[pc]? = some (.add d i 29))
    (hd : d < limit) (hl : limit ≤ 30) (hi : i < 30)
    (src : mem i = ↑x) (zero : mem 29 = 0) (hx : x.size ≤ w) :
    Path P limit (Row.rate w) pc mem (pc + 1) (mem.update d x) 1 := by
  simpa only [add_zero] using add_reg op hd hl hi (by decide) src zero
    (show bits (↑x) ≤ w from hx) (show bits 0 ≤ w from Nat.zero_le _)

/-- Install the initial table cursor and counter without touching the input region. -/
theorem start (place : Structured.At P e (producer e)) (h : Header mem l m n base count)
    (hw : (base + count).size ≤ w) :
    ∃ r, Path P 30 (Row.rate w) e mem (e + 4) r 4 ∧ Ready r l m n base count base count := by
  let a := mem.update 28 1
  let b := a.update 29 0
  let c := b.update 17 base
  let r := c.update 24 count
  have one : Path P 30 (Row.rate w) e mem (e + 1) a 1 := by
    refine .one (fetch place 0 (.const 28 1) rfl) rfl rfl ?_
    change 7 ≤ Row.rate w
    unfold Row.rate; omega
  have zero : Path P 30 (Row.rate w) (e + 1) a (e + 2) b 1 := by
    refine .one (fetch place 1 (.const 29 0) rfl) rfl rfl ?_
    change 6 ≤ Row.rate w
    unfold Row.rate; omega
  have addr : Path P 30 (Row.rate w) (e + 2) b (e + 3) c 1 :=
    copy (fetch place 2 (.add 17 26 29) rfl) (by decide) le_rfl (by decide)
      (by simp [b, a, Finsupp.update_apply, h.table] : b 26 = ↑base) (by simp [b])
      ((Nat.size_le_size (Nat.le_add_right ..)).trans hw)
  have cnt : Path P 30 (Row.rate w) (e + 3) c (e + 4) r 1 :=
    copy (fetch place 3 (.add 24 27 29) rfl) (by decide) le_rfl (by decide)
      (by simp [c, b, a, Finsupp.update_apply, h.length] : c 27 = ↑count)
      (by simp [c, b, Finsupp.update_apply]) ((Nat.size_le_size (Nat.le_add_left ..)).trans hw)
  refine ⟨r, ((one.seq zero).seq addr).seq cnt,
    ⟨⟨h.low, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
  all_goals simp [r, c, b, a, Finsupp.update_apply, h.rows, h.cols, h.matrix,
    h.target, h.coeff, h.stride, h.table, h.length]

/-- Charge the fetch that either enters the next call or leaves the loop. -/
theorem branch (place : Structured.At P e (producer e))
    (h : Ready mem l m n base count pos left)
    (target : (e + 64).size ≤ w) (sz : left.size ≤ w) :
    Path P 30 (Row.rate w) (e + 4) mem (if left = 0 then e + 5 else e + 6) mem 1 := by
  refine .one (fetch place 4 (.jmpPos 24 (e + 6)) rfl) rfl ?_ ?_
  · simp [CVPMachine.RAM.Instr.exec, h.remaining]
    split <;> split <;> omega
  · change 6 + (e + 6).size + bits (mem 24) ≤ Row.rate w
    rw [h.remaining]
    change 6 + (e + 6).size + left.size ≤ Row.rate w
    have := (Nat.size_le_size (by omega : e + 6 ≤ e + 64)).trans target
    unfold Row.rate; omega

/-- Transfer control using the positive unit outside the matrix register file. -/
theorem jump (place : Structured.At P e (producer e)) (i j : ℕ)
    (hf : (producer e)[i]? = some (.jmpPos 28 (e + j))) (hj : j ≤ 64)
    (one : mem 28 = 1) (hw : (e + 64).size ≤ w) :
    Path P 30 (Row.rate w) (e + i) mem (e + j) mem 1 := by
  refine .one (fetch place i _ hf) rfl ?_ ?_
  · simp [CVPMachine.RAM.Instr.exec, one]
  · change 6 + (e + j).size + bits (mem 28) ≤ Row.rate w
    rw [one]
    change 6 + (e + j).size + 1 ≤ Row.rate w
    have := (Nat.size_le_size (Nat.add_le_add_left hj e)).trans hw
    unfold Row.rate; omega

end CVPBase.Selection.Batch
