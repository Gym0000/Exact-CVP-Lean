/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Encoding.StreamCode

/-!
# Checking the input before an indirect read

At either loop entrance the current cursor is subtracted from the exclusive
end. Inside a unary prefix, k digits and a sign must still fit after the
prospective read. All three subtractions are signed.
-/

@[expose] public section

namespace CVPBase.IntegerStream
open CVPMachine.Algorithm CVPBase.RAM

variable {P : Program} {e stop w dst a k : ℕ} {m : Memory}

/-- A count of k consecutive ones has been seen. The cursor refers to
the next bit, which has not yet been read. -/
structure Scan (stop dst a k : ℕ) (m : Memory) : Prop extends Stable stop dst m where
  /-- Address of the next unary bit. -/
  ptr : m 1 = ↑a
  /-- Length accumulated before the next test. -/
  count : m 4 = ↑k

/-- Subtract the input cursor from the exclusive end at either loop head. -/
theorem remaining (h : Placed P e stop w) (s : Stable stop dst m) (ptr : m 1 = ↑a)
    (ha : a ≤ stop) (i : ℕ) (op : (code e)[i]? = some (.sub 9 6 1)) :
    Path P 12 (rate w) (e + i) m (e + i + 1) (m.update 9 (↑stop - ↑a)) 1 := by
  refine .one (h.fetch i _ op) rfl ?_ ?_
  · simp only [CVPMachine.RAM.Instr.exec, s.last, ptr]
  · change 9 + bits (m 6) + bits (m 1) ≤ _
    rw [s.last, ptr]
    change 9 + stop.size + a.size ≤ rate w
    have := h.size ha
    have := h.last
    unfold rate; omega

/-- A signed counter can reach minus one when the final sign is absent. -/
theorem guard (h : Placed P e stop w) (s : Scan stop dst a k m)
    (enough : a + k ≤ stop) (lo : 12 ≤ a) :
    ∃ r, Path P 12 (rate w) (e + 7) m
      (if a + k + 1 < stop then e + 12 else e + 11) r 4 ∧ Scan stop dst a k r := by
  let u := m.update 9 (↑stop - ↑a)
  let v := u.update 9 (↑stop - ↑a - ↑k)
  let r := v.update 9 (↑stop - ↑a - ↑k - 1)
  have first := remaining h s.toStable s.ptr (by omega) 7 rfl
  have left : u 9 = ↑stop - ↑a := by simp [u]
  have cnt : u 4 = ↑k := by simp [u, Finsupp.update_apply, s.count]
  have free : v 9 = ↑stop - ↑a - ↑k := by simp [v]
  have unit : v 8 = 1 := by simp [v, u, Finsupp.update_apply, s.one]
  have test : r 9 = ↑stop - ↑a - ↑k - 1 := by simp [r]
  have second : Path P 12 (rate w) (e + 8) u (e + 9) v 1 := by
    refine .one (h.fetch 8 (.sub 9 9 4) rfl) rfl ?_ ?_
    · simp only [CVPMachine.RAM.Instr.exec, left, cnt, v]
    · change 12 + bits (u 9) + bits (u 4) ≤ _
      rw [left, cnt]
      have hz : bits ((↑stop : ℤ) - ↑a) ≤ w := h.size (by omega)
      have hk : bits (↑k : ℤ) ≤ w := h.size (by omega)
      unfold rate; omega
  have third : Path P 12 (rate w) (e + 9) v (e + 10) r 1 := by
    refine .one (h.fetch 9 (.sub 9 9 8) rfl) rfl ?_ ?_
    · simp only [CVPMachine.RAM.Instr.exec, free, unit, r]
    · change 13 + bits (v 9) + bits (v 8) ≤ _
      rw [free, unit]
      change 13 + bits ((↑stop : ℤ) - ↑a - ↑k) + 1 ≤ rate w
      have hz : bits ((↑stop : ℤ) - ↑a - ↑k) ≤ w := h.size (by omega)
      unfold rate; omega
  have jump : Path P 12 (rate w) (e + 10) r
      (if a + k + 1 < stop then e + 12 else e + 11) r 1 := by
    refine .one (h.fetch 10 (.jmpPos 9 (e + 12)) rfl) rfl ?_ ?_
    · have cond : 0 < r 9 ↔ a + k + 1 < stop := by rw [test]; omega
      simp only [CVPMachine.RAM.Instr.exec, cond]
    · change 5 + (e + 12).size + bits (r 9) ≤ _
      rw [test]
      have hz : bits ((↑stop : ℤ) - ↑a - ↑k - 1) ≤ w := h.size (by omega)
      have := h.target (by decide : 12 ≤ 46)
      unfold rate; omega
  have stable : Stable stop dst r :=
    ((s.toStable.update 9 _ (by decide)).update 9 _ (by decide)).update 9 _ (by decide)
  refine ⟨r, ((first.seq second).seq third).seq jump, stable, ?_, ?_⟩
  · simp [r, v, u, Finsupp.update_apply, s.ptr]
  · simp [r, v, u, Finsupp.update_apply, s.count]

end CVPBase.IntegerStream
