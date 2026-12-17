/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Encoding.StreamGuard

/-!
# The charged unary loop

A set bit increments the count and returns to the guard. A clear bit
enters the magnitude reader with the exact length in register 4.
-/

@[expose] public section

namespace CVPBase.IntegerStream
open CVPMachine.Algorithm CVPBase.RAM

variable {P : Program} {e stop w dst a k : ℕ} {m : Memory}

/-- Test the available space, read one bit and choose the continuation.
The premise reserves enough room for at least a terminator and the data. -/
private theorem read (h : Placed P e stop w) (s : Scan stop dst a k m)
    (lo : 12 ≤ a) (room : a + k + 1 < stop) {b : Bool} (tag : m a = if b then 2 else 1) :
    ∃ r, Path P 12 (rate w) (e + 7) m (if b then e + 17 else e + 16) r 8 ∧
      Scan stop dst (a + 1) k r := by
  obtain ⟨u, test, inv⟩ := guard h s (by omega) lo
  rw [ite_eq_left room] at test
  let v := u.update 2 (u a)
  let q := v.update 1 (↑(a + 1))
  let r := q.update 2 (q 2 - q 8)
  have tag' := (test.frame lo).trans tag
  have small : bits (u a) ≤ 2 := by rw [tag']; cases b <;> decide
  have size := h.size (by omega : a ≤ stop)
  have load : Path P 12 (rate w) (e + 12) u (e + 13) v 1 := by
    refine .one (h.fetch 12 (.load 2 1) rfl) rfl ?_ ?_
    · simp only [CVPMachine.RAM.Instr.exec, inv.ptr, Int.toNat_natCast, v]
    · change 4 + bits (u 1) + bits (u (u 1).toNat) ≤ _
      rw [inv.ptr, Int.toNat_natCast]
      change 4 + a.size + bits (u a) ≤ rate w
      unfold rate; omega
  have ptr : v 1 = ↑a := by simp [v, Finsupp.update_apply, inv.ptr]
  have unit : v 8 = 1 := by simp [v, Finsupp.update_apply, inv.one]
  have adv : Path P 12 (rate w) (e + 13) v (e + 14) q 1 := by
    refine .one (h.fetch 13 (.add 1 1 8) rfl) rfl ?_ ?_
    · simp [CVPMachine.RAM.Instr.exec, ptr, unit, q]
    · change 7 + bits (v 1) + bits (v 8) ≤ _
      rw [ptr, unit]
      change 7 + a.size + 1 ≤ rate w
      unfold rate; omega
  have digit : q 2 = u a := by simp [q, v, Finsupp.update_apply]
  have one : q 8 = 1 := by simp [q, Finsupp.update_apply, unit]
  have strip : Path P 12 (rate w) (e + 14) q (e + 15) r 1 := by
    refine .one (h.fetch 14 (.sub 2 2 8) rfl) rfl rfl ?_
    change 9 + bits (q 2) + bits (q 8) ≤ _
    rw [digit, one]
    change 9 + bits (u a) + 1 ≤ rate w
    unfold rate; omega
  have bit : r 2 = if b then 1 else 0 := by cases b <;> simp [r, digit, tag', one]
  have branch : Path P 12 (rate w) (e + 15) r (if b then e + 17 else e + 16) r 1 := by
    refine .one (h.fetch 15 (.jmpPos 2 (e + 17)) rfl) rfl ?_ ?_
    · cases b <;> simp [CVPMachine.RAM.Instr.exec, bit]
    · change 3 + (e + 17).size + bits (r 2) ≤ _
      have : bits (r 2) ≤ 1 := by rw [bit]; cases b <;> decide
      have := h.target (by decide : 17 ≤ 46)
      unfold rate; omega
  have stable : Stable stop dst r :=
    ((inv.toStable.update 2 _ (by decide)).update 1 _ (by decide)).update 2 _ (by decide)
  refine ⟨r, (((test.seq load).seq adv).seq strip).seq branch, stable, ?_, ?_⟩
  · simp [r, q, Finsupp.update_apply]
  · simp [r, q, v, Finsupp.update_apply, inv.count]

/-- One complete trip around the unary loop including the back edge. -/
private theorem more (h : Placed P e stop w) (s : Scan stop dst a k m)
    (lo : 12 ≤ a) (room : a + k + 1 < stop) (tag : m a = 2) :
    ∃ r, Path P 12 (rate w) (e + 7) m (e + 7) r 10 ∧ Scan stop dst (a + 1) (k + 1) r := by
  obtain ⟨u, path, inv⟩ := read h s lo room (b := true) tag
  let r := u.update 4 (↑(k + 1))
  have inc : Path P 12 (rate w) (e + 17) u (e + 18) r 1 := by
    refine .one (h.fetch 17 (.add 4 4 8) rfl) rfl ?_ ?_
    · simp [CVPMachine.RAM.Instr.exec, inv.count, inv.one, r]
    · change 11 + bits (u 4) + bits (u 8) ≤ _
      rw [inv.count, inv.one]
      change 11 + k.size + 1 ≤ rate w
      have := h.size (by omega : k ≤ stop)
      unfold rate; omega
  have stable : Stable stop dst r := inv.toStable.update 4 _ (by decide)
  exact ⟨r, (path.seq inc).seq (h.jump 18 7 rfl (by decide) stable.one), stable,
    by simp [r, Finsupp.update_apply, inv.ptr], by simp [r]⟩

/-- Consume a run of ones, checking the remaining input at every iteration. -/
theorem ones (h : Placed P e stop w) (s : Stable stop dst m) (ptr : m 1 = ↑a)
    (lo : 12 ≤ a) (n : ℕ) (room : a + 2 * n ≤ stop)
    (input : ∀ j < n, m (a + j) = 2) :
    ∃ r, Path P 12 (rate w) (e + 6) m (e + 7) r (1 + 10 * n) ∧ Scan stop dst (a + n) n r := by
  induction n with
  | zero =>
    let u := m.update 4 0
    have reset : Path P 12 (rate w) (e + 6) m (e + 7) u 1 := by
      refine .one (h.fetch 6 (.const 4 0) rfl) rfl rfl ?_
      change 4 ≤ rate w
      unfold rate; omega
    exact ⟨u, reset, s.update 4 0 (by decide), by simp [u, Finsupp.update_apply, ptr],
      by simp [u]⟩
  | succ n ih =>
    obtain ⟨u, path, inv⟩ := ih (by omega) (fun j hj => input j (by omega))
    have tag := (path.frame (show 12 ≤ a + n by omega)).trans (input n (by omega))
    obtain ⟨r, step, done⟩ := more h inv (by omega) (by omega) tag
    rw [show 1 + 10 * (n + 1) = 1 + 10 * n + 10 by omega]
    exact ⟨r, path.seq step, done⟩

/-- Consume the terminator and enter the digit reader. -/
theorem delimiter (h : Placed P e stop w) (s : Scan stop dst a k m)
    (lo : 12 ≤ a) (room : a + k + 1 < stop) (tag : m a = 1) :
    ∃ r, Path P 12 (rate w) (e + 7) m (e + 19) r 9 ∧ Scan stop dst (a + 1) k r := by
  obtain ⟨r, path, inv⟩ := read h s lo room (b := false) tag
  exact ⟨r, path.seq (h.jump 16 19 rfl (by decide) inv.one), inv⟩

end CVPBase.IntegerStream
