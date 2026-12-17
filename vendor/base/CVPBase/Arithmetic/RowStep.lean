/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Arithmetic.Row

/-! # One pass through the signed multiply-accumulate loop -/

@[expose] public section

namespace CVPBase.Distance.Row
open CVPMachine.Algorithm CVPBase.RAM

variable {P : Program} {e w a b n : ℕ} {m : Memory} {s : ℤ}

/-- The unit register makes this conditional branch an unconditional jump. -/
theorem jump (h : Placed P e w) (i j : ℕ)
    (hf : (code e)[i]? = some (.jmpPos 5 (e + j))) (hj : j ≤ 14) (one : m 5 = 1) :
    Path P 8 (rate w) (e + i) m (e + j) m 1 := by
  refine .one (h.fetch i _ hf) rfl ?_ ?_
  · simp [CVPMachine.RAM.Instr.exec, one]
  · change 4 + addressBits (e + j) + bits (m 5) ≤ rate w
    rw [one]
    change 4 + addressBits (e + j) + 1 ≤ rate w
    have := h.dest j hj
    unfold rate; omega

/-- The remaining count selects the multiplication block or the final square. -/
theorem branch (h : Placed P e w) (ready : Ready m a b n s) (hw : n.size ≤ w) :
    Path P 8 (rate w) (e + 3) m (if n = 0 then e + 4 else e + 6) m 1 := by
  refine .one (h.fetch 3 (.jmpPos 0 (e + 6)) rfl) rfl ?_ ?_
  · simp [CVPMachine.RAM.Instr.exec, ready.count]
    split <;> split <;> omega
  · change 1 + addressBits (e + 6) + bits (m 0) ≤ rate w
    rw [ready.count]
    change 1 + addressBits (e + 6) + n.size ≤ rate w
    have := h.dest 6 (by decide)
    unfold rate; omega

/-- The instruction budget includes the product of the two operand widths. -/
theorem mul_price {x y : ℤ} (hx : bits x ≤ w) (hy : bits y ≤ w) :
    10 + (bits x + 1) * (bits y + 1) ≤ rate w := by
  have := Nat.mul_le_mul (Nat.add_le_add_right hx 1) (Nat.add_le_add_right hy 1)
  unfold rate
  rw [sq]
  omega

/-- Load the operands at both cursors, multiply them and add the result to the running
total. -/
theorem accumulate (h : Placed P e w) {A z : Fin (n + 1) → ℤ}
    (ready : Ready m a b (n + 1) s) (data : Layout m a b A z) (f : Fits a b w A z s) :
    ∃ u, Path P 8 (rate w) (e + 6) m (e + 10) u 4 ∧
      Ready u a b (n + 1) (s + A 0 * z 0) := by
  let v := m.update 6 (A 0)
  let r := v.update 7 (z 0)
  let q := r.update 6 (A 0 * z 0)
  let u := q.update 4 (s + A 0 * z 0)
  have left : m (m 1).toNat = A 0 := by
    rw [ready.row, Int.toNat_natCast]; exact data.row 0
  have loadA : Path P 8 (rate w) (e + 6) m (e + 7) v 1 := by
    refine .one (h.fetch 6 (.load 6 1) rfl) rfl ?_ ?_
    · simp only [CVPMachine.RAM.Instr.exec, left, v]
    · change 5 + bits (m 1) + bits (m (m 1).toNat) ≤ rate w
      rw [left, ready.row]
      change 5 + a.size + bits (A 0) ≤ rate w
      have : a.size ≤ w := (Nat.size_le_size (Nat.le_add_right ..)).trans f.rowEnd
      have := f.row 0
      unfold rate; omega
  have ptr : v 2 = ↑b := by simp [v, Finsupp.update_apply, ready.coeff]
  have right : v (v 2).toNat = z 0 := by
    rw [ptr, Int.toNat_natCast, loadA.frame data.coeffLow]
    exact data.coeff 0
  have loadZ : Path P 8 (rate w) (e + 7) v (e + 8) r 1 := by
    refine .one (h.fetch 7 (.load 7 2) rfl) rfl ?_ ?_
    · simp only [CVPMachine.RAM.Instr.exec, right, r]
    · change 6 + bits (v 2) + bits (v (v 2).toNat) ≤ rate w
      rw [right, ptr]
      change 6 + b.size + bits (z 0) ≤ rate w
      have : b.size ≤ w := (Nat.size_le_size (Nat.le_add_right ..)).trans f.coeffEnd
      have := f.coeff 0
      unfold rate; omega
  have l : r 6 = A 0 := by simp [r, v, Finsupp.update_apply]
  have d : r 7 = z 0 := by simp [r]
  have mul : Path P 8 (rate w) (e + 8) r (e + 9) q 1 := by
    refine .one (h.fetch 8 (.mul 6 6 7) rfl) rfl ?_ ?_
    · simp only [CVPMachine.RAM.Instr.exec, l, d, q]
    · change 10 + (bits (r 6) + 1) * (bits (r 7) + 1) ≤ rate w
      rw [l, d]; exact mul_price (f.row 0) (f.coeff 0)
  have total : q 4 = s := by simp [q, r, v, Finsupp.update_apply, ready.sum]
  have prod : q 6 = A 0 * z 0 := by simp [q]
  have add : Path P 8 (rate w) (e + 9) q (e + 10) u 1 := by
    refine .one (h.fetch 9 (.add 4 4 6) rfl) rfl ?_ ?_
    · simp only [CVPMachine.RAM.Instr.exec, total, prod, u]
    · change 10 + bits (q 4) + bits (q 6) ≤ rate w
      rw [total, prod]
      have bud := f.budget
      rw [Fin.sum_univ_succ] at bud
      have hs : bits s ≤ w := Nat.size_le.mpr (by omega)
      have hp : bits (A 0 * z 0) ≤ w := Nat.size_le.mpr (by omega)
      unfold rate; omega
  refine ⟨u, ((loadA.seq loadZ).seq mul).seq add, ?_⟩
  constructor <;> simp [u, q, r, v, Finsupp.update_apply, ready.count, ready.row,
    ready.coeff, ready.one]

end CVPBase.Distance.Row
