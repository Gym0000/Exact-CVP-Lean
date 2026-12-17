/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Arithmetic.Rows

/-! # Fetching a matrix row and entering the shared dot-product program -/

@[expose] public section

namespace CVPBase.Distance.Rows

open CVPMachine.Algorithm CVPBase.RAM

variable {P : Program} {e w m n g v : ℕ} {l : Layout} {s : ℤ}
  {mem : Memory}

/-- Charge a direct addition in the outer loop. All register addresses
are below 17, hence each contributes at most five bits. -/
theorem add_reg {pc d i j limit : ℕ} {x y : ℤ}
    (op : P[pc]? = some (.add d i j)) (hd : d < limit) (hlim : limit ≤ 17)
    (hi : i < 17) (hj : j < 17)
    (left : mem i = x) (right : mem j = y) (hx : bits x ≤ w) (hy : bits y ≤ w) :
    Path P limit (Row.rate w) pc mem (pc + 1) (mem.update d (x + y)) 1 :=
  Path.add_reg op hd hlim hi hj (by decide) left right hx hy (Nat.le_add_right ..)

/-- Use the zero register to copy one operand into the inner register file. -/
theorem copy_arg {pc d i : ℕ} {x : ℤ} (op : P[pc]? = some (.add d i 16))
    (hd : d < 8) (hi : i < 17) (val : mem i = x) (zero : mem 16 = 0)
    (hx : bits x ≤ w) :
    Path P 8 (Row.rate w) pc mem (pc + 1) (mem.update d x) 1 := by
  simpa only [add_zero] using add_reg op hd (by decide) hi (by decide) val zero hx
    (show bits 0 ≤ w from Nat.zero_le _)

/-- Start the loop without relying on zeroed scratch space. -/
theorem start (place : Structured.At P e (code e)) (h : Header mem l m n) (w : ℕ) :
    ∃ r, Path P 17 (Row.rate w) e mem (e + 3) r 3 ∧ Ready r l m n 0 := by
  let a := mem.update 14 0
  let b := a.update 15 1
  let r := b.update 16 0
  have x : Path P 17 (Row.rate w) e mem (e + 1) a 1 := by
    refine .one (fetch place 0 (.const 14 0) rfl) rfl rfl ?_
    change 5 ≤ Row.rate w
    unfold Row.rate; omega
  have y : Path P 17 (Row.rate w) (e + 1) a (e + 2) b 1 := by
    refine .one (fetch place 1 (.const 15 1) rfl) rfl rfl ?_
    change 6 ≤ Row.rate w
    unfold Row.rate; omega
  have z : Path P 17 (Row.rate w) (e + 2) b (e + 3) r 1 := by
    refine .one (fetch place 2 (.const 16 0) rfl) rfl rfl ?_
    change 6 ≤ Row.rate w
    unfold Row.rate; omega
  refine ⟨r, (x.seq y).seq z, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩⟩ <;>
    simp [r, b, a, Finsupp.update_apply, h.rows, h.cols, h.matrix, h.target, h.coeff, h.stride]

/-- Test the row count. An empty matrix skips all indirect reads. -/
theorem branch (place : Structured.At P e (code e)) (h : Ready mem l m n s)
    (f : Bounds l m n e g v w) :
    Path P 17 (Row.rate w) (e + 3) mem (if m = 0 then e + 4 else e + 5) mem 1 := by
  refine .one (fetch place 3 (.jmpPos 8 (e + 5)) rfl) rfl ?_ ?_
  · simp [CVPMachine.RAM.Instr.exec, h.rows]
    split <;> split <;> omega
  · change 5 + (e + 5).size + bits (mem 8) ≤ Row.rate w
    rw [h.rows]
    change 5 + (e + 5).size + m.size ≤ Row.rate w
    have : (e + 5).size ≤ w := (Nat.size_le_size (by omega : e + 5 ≤ e + 28)).trans f.jump
    have : m.size ≤ w := (Nat.size_le_size (Nat.le_add_left ..)).trans f.target
    unfold Row.rate; omega

/-- Both backward and return jumps use the positive unit in cell 15. -/
theorem jump (place : Structured.At P e (code e)) (i j : ℕ)
    (hf : (code e)[i]? = some (.jmpPos 15 (e + j))) (hj : j ≤ 28)
    (one : mem 15 = 1) (hw : (e + 28).size ≤ w) :
    Path P 17 (Row.rate w) (e + i) mem (e + j) mem 1 := by
  refine .one (fetch place i _ hf) rfl ?_ ?_
  · simp [CVPMachine.RAM.Instr.exec, one]
  · change 5 + (e + j).size + bits (mem 15) ≤ Row.rate w
    rw [one]
    change 5 + (e + j).size + 1 ≤ Row.rate w
    have := (Nat.size_le_size (Nat.add_le_add_left hj e)).trans hw
    unfold Row.rate; omega

/-- Three register copies and a target load set up the arguments to the inner loop.
The outer control block in cells 8–16 is preserved even across the target load. -/
theorem prepare (place : Structured.At P e (code e))
    {A : Fin (m + 1) → Fin n → ℤ} {u : Fin (m + 1) → ℤ} {z : Fin n → ℤ}
    (h : Ready mem l (m + 1) n s) (d : Data mem l A u z) (f : Bounds l (m + 1) n e g v w)
    (ht : bits (u 0) ≤ g) :
    ∃ r, Path P 8 (Row.rate w) (e + 5) mem (e + 9) r 4 ∧
      Row.Input r l.matrix l.coeff (A 0) z (u 0) := by
  let a := mem.update 0 n
  let b := a.update 1 l.matrix
  let c := b.update 2 l.coeff
  let r := c.update 3 (u 0)
  have size := f.row
  unfold Row.width at size
  have rowsize := Nat.size_le_size (Nat.le_add_right l.matrix n)
  have coefsize := Nat.size_le_size (Nat.le_add_right l.coeff n)
  have nsize : n.size ≤ (n + 1).size := Nat.size_le_size (Nat.le_succ n)
  have cnt : Path P 8 (Row.rate w) (e + 5) mem (e + 6) a 1 :=
    copy_arg (fetch place 5 (.add 0 9 16) rfl) (by decide) (by decide) h.cols h.zero
      (show n.size ≤ w by omega)
  have ptr : a 10 = ↑l.matrix := (cnt.frame (by decide : 8 ≤ 10)).trans h.matrix
  have zero : a 16 = 0 := (cnt.frame (by decide : 8 ≤ 16)).trans h.zero
  have mat : Path P 8 (Row.rate w) (e + 6) a (e + 7) b 1 :=
    copy_arg (fetch place 6 (.add 1 10 16) rfl) (by decide) (by decide) ptr zero
      (show l.matrix.size ≤ w by omega)
  have src : b 12 = ↑l.coeff := ((cnt.seq mat).frame (by decide : 8 ≤ 12)).trans h.coeff
  have bz : b 16 = 0 := ((cnt.seq mat).frame (by decide : 8 ≤ 16)).trans h.zero
  have vec : Path P 8 (Row.rate w) (e + 7) b (e + 8) c 1 :=
    copy_arg (fetch place 7 (.add 2 12 16) rfl) (by decide) (by decide) src bz
      (show l.coeff.size ≤ w by omega)
  have pre := (cnt.seq mat).seq vec
  have srcT : c 11 = ↑l.target := (pre.frame (by decide : 8 ≤ 11)).trans h.target
  have val : c (c 11).toNat = u 0 := by
    have lo : 8 ≤ l.target := le_trans (by decide) d.targetLow
    rw [srcT, Int.toNat_natCast, pre.frame lo]
    exact d.target 0
  have load : Path P 8 (Row.rate w) (e + 8) c (e + 9) r 1 := by
    refine .one (fetch place 8 (.load 3 11) rfl) rfl ?_ ?_
    · simp only [CVPMachine.RAM.Instr.exec, val, r]
    · change 7 + bits (c 11) + bits (c (c 11).toNat) ≤ Row.rate w
      rw [val, srcT]
      change 7 + l.target.size + bits (u 0) ≤ Row.rate w
      have : l.target.size ≤ w := (Nat.size_le_size (Nat.le_add_right ..)).trans f.target
      unfold Row.rate; omega
  have step := pre.seq load
  have low : 8 ≤ l.matrix := le_trans (by decide) d.matrixLow
  have low' : 8 ≤ l.coeff := le_trans (by decide) d.coeffLow
  refine ⟨r, step, ⟨⟨low, low', ?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
  · intro j
    rw [step.frame (low.trans (Nat.le_add_right ..))]
    simpa using d.matrix 0 j
  · intro j
    rw [step.frame (low'.trans (Nat.le_add_right ..))]
    exact d.coeff j
  all_goals simp [r, c, b, a, Finsupp.update_apply]

end CVPBase.Distance.Rows
