/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Arithmetic.RowsSetup

/-!
# One charged iteration of the matrix program

The inner loop has its own eight registers. Its entire execution preserves
the outer cursors and the accumulated score. After consuming the result,
the outer loop advances the matrix cursor by the actual row stride.
-/

@[expose] public section

namespace CVPBase.Distance.Rows

open CVPMachine.Algorithm CVPBase.RAM

variable {P : Program} {e w m n g v : ℕ} {l : Layout} {s : ℤ}
  {mem mem' : Memory}

/-- A subroutine using registers 0 through 7 preserves the outer control block. -/
theorem Ready.keep (h : Ready mem l m n s) {a b k r : ℕ}
    (path : Path P 8 r a mem b mem' k) : Ready mem' l m n s := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals rw [path.frame (by decide)]
  all_goals first | exact h.rows | exact h.cols | exact h.matrix | exact h.target
                  | exact h.coeff | exact h.stride | exact h.total | exact h.one | exact h.zero

/-- A smaller operand bound costs no more at the common per-step rate. -/
theorem row_rate_mono {a b : ℕ} (h : a ≤ b) : Row.rate a ≤ Row.rate b :=
  Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 2 h) 16)
    (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) 2)

/-- Execute the count test, argument setup and single-row program, up to the
instruction that adds the squared residual to the running total. -/
theorem evaluate (place : Structured.At P e (code e))
    {A : Fin (m + 1) → Fin n → ℤ} {u : Fin (m + 1) → ℤ} {z : Fin n → ℤ}
    (h : Ready mem l (m + 1) n s) (d : Data mem l A u z) (f : Bounds l (m + 1) n e g v w)
    (ha : ∀ j, bits (A 0 j) ≤ g) (hz : ∀ j, bits (z j) ≤ v) (hu : bits (u 0) ≤ g) :
    ∃ r, Path P 17 (Row.rate w) (e + 3) mem (e + 23) r (9 * n + 11) ∧
      Ready r l (m + 1) n s ∧ r 4 = ((∑ j, A 0 j * z j) - u 0) ^ 2 := by
  have test : Path P 17 (Row.rate w) (e + 3) mem (e + 5) mem 1 :=
    branch place h f
  obtain ⟨r, setup, input⟩ := prepare place h d f hu
  have inner : Structured.At P (e + 9) (Row.code (e + 9)) := by
    unfold code at place
    exact place.left.right
  obtain ⟨out, call, res⟩ := Row.path_run inner input ha hz hu
  have sectionPath := setup.seq (call.mono_rate (row_rate_mono f.row))
  refine ⟨out, ?_, h.keep sectionPath, res⟩
  rw [show 9 * n + 11 = 1 + (4 + (9 * n + 6)) by omega]
  exact test.seq (sectionPath.widen (by decide))

/-- Add one row and update both cursors, returning to the outer count test. -/
theorem advance (place : Structured.At P e (code e)) {value : ℤ}
    (h : Ready mem l (m + 1) n s) (f : Bounds l (m + 1) n e g v w)
    (res : mem 4 = value) (hs : bits s ≤ w) (hv : bits value ≤ w) :
    ∃ out, Path P 17 (Row.rate w) (e + 23) mem (e + 3) out 5 ∧
      Ready out l.next m n (s + value) := by
  let a := mem.update 14 (s + value)
  let b := a.update 10 (↑l.matrix + ↑l.stride)
  let c := b.update 11 (↑l.target + 1)
  let out := c.update 8 m
  have add : Path P 17 (Row.rate w) (e + 23) mem (e + 24) a 1 :=
    add_reg (fetch place 23 (.add 14 14 4) rfl) (by decide) le_rfl
      (by decide) (by decide) h.total res hs hv
  have base : a 10 = ↑l.matrix := by simp [a, Finsupp.update_apply, h.matrix]
  have stride : a 13 = ↑l.stride := by simp [a, Finsupp.update_apply, h.stride]
  have ma : l.matrix.size ≤ w := by
    have := f.row
    unfold Row.width at this
    have := Nat.size_le_size (Nat.le_add_right l.matrix n)
    omega
  have mat : Path P 17 (Row.rate w) (e + 24) a (e + 25) b 1 :=
    add_reg (fetch place 24 (.add 10 10 13) rfl) (by decide) le_rfl
      (by decide) (by decide) base stride ma f.stride
  have target : b 11 = ↑l.target := by simp [b, a, Finsupp.update_apply, h.target]
  have unit : b 15 = 1 := by simp [b, a, Finsupp.update_apply, h.one]
  have ta : l.target.size ≤ w :=
    (Nat.size_le_size (Nat.le_add_right ..)).trans f.target
  have one : bits 1 ≤ w :=
    (Nat.size_le_size (show 1 ≤ e + 28 by omega)).trans f.jump
  have tgt : Path P 17 (Row.rate w) (e + 25) b (e + 26) c 1 :=
    add_reg (fetch place 25 (.add 11 11 15) rfl) (by decide) le_rfl
      (by decide) (by decide) target unit ta one
  have count : c 8 = ↑(m + 1) := by simp [c, b, a, Finsupp.update_apply, h.rows]
  have step : c 15 = 1 := by simp [c, Finsupp.update_apply, unit]
  have dec : Path P 17 (Row.rate w) (e + 26) c (e + 27) out 1 := by
    refine .one (fetch place 26 (.sub 8 8 15) rfl) rfl ?_ ?_
    · simp [CVPMachine.RAM.Instr.exec, count, step, out]
    · change 13 + bits (c 8) + bits (c 15) ≤ Row.rate w
      rw [count, step]
      change 13 + (m + 1).size + 1 ≤ Row.rate w
      have : (m + 1).size ≤ w := (Nat.size_le_size (Nat.le_add_left ..)).trans f.target
      unfold Row.rate; omega
  have back := jump place 27 3 rfl (by decide) (mem := out)
    (by simp [out, Finsupp.update_apply, step]) f.jump
  refine ⟨out, (((add.seq mat).seq tgt).seq dec).seq back,
    ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩⟩
  all_goals simp [out, c, b, a, Finsupp.update_apply, Layout.next, h.cols, h.coeff,
    h.stride, h.one, h.zero]

end CVPBase.Distance.Rows
