/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.RAM.RelocateBank

/-!
# Setting up the two cursors

The count is signed. A short input starts with a negative count, so even
the first loop test must precede the first indirect read.
-/

@[expose] public section

namespace CVPBase.RAM.Relocate
open CVPMachine.Algorithm

variable {P : Program} {e w : ℕ} {xs : List Bool} {m : Memory}

/-- A caller can find the relocated input using only registers 0, 1 and 3. -/
structure Pointers (xs : List Bool) (m : Memory) : Prop where
  /-- Length, also stored in the protected buffer. -/
  len : m 0 = ↑xs.length
  /-- First tag address. -/
  ptr : m 1 = ↑(base xs.length)
  /-- Address of the protected length cell. -/
  addr : m 3 = ↑(base xs.length - 1)

/-- At the loop test, the first `min i xs.length` occurrences have been saved.
The next source and destination pointers are valid for a read and write
only on the positive branch. -/
structure Carry (xs : List Bool) (m : Memory) (i : ℕ) : Prop extends Pointers xs m where
  /-- Loop increment. -/
  unit : m 2 = 1
  /-- Signed number of remaining tags. -/
  left : m 5 = (↑xs.length : ℤ) - ↑i
  /-- Destination cursor. -/
  dst : m 6 = ↑(base xs.length + i)
  /-- Source cursor. -/
  src : m 7 = ↑(i + 1)
  /-- Saved length. -/
  header : m (base xs.length - 1) = ↑xs.length
  /-- The copied prefix is at its permanent location. -/
  copied : ∀ j, j < i → j < xs.length → m (base xs.length + j) = loadBits xs (j + 1)
  /-- The rest is still in the original input. -/
  unread : ∀ j, i ≤ j → j < xs.length → m (j + 1) = loadBits xs (j + 1)

/-- Install the protected length and start the loop after the fixed spill. -/
theorem prepare (h : Placed P e xs.length w) (inv : Bank xs m) :
    ∃ r, Path P (limit xs.length) (rate w) (e + 27) m (e + 34) r 7 ∧ Carry xs r 8 := by
  let b := base xs.length
  let a := m.update 2 1
  let d := a.update 3 (↑(b - 1))
  let t := d.update (b - 1) (d 0)
  let u := t.update 4 8
  let v := u.update 5 (↑xs.length - 8)
  let q := v.update 6 (↑(b + 8))
  let r := q.update 7 9
  have hb : 32 ≤ b := le_max_left ..
  have hs : xs.length < b - 1 := (separation _).2
  have room : b + 8 ≤ limit xs.length := by unfold limit b; omega
  have size := h.size room
  have low : b - 1 < limit xs.length := by omega
  have len := h.len
  have pa : a 1 = ↑b := by simp [a, Finsupp.update_apply, inv.ptr, b]
  have one : a 2 = 1 := by simp [a]
  have addr : d 3 = ↑(b - 1) := by simp [d]
  have zero : d 0 = ↑xs.length := by simp [d, a, Finsupp.update_apply, inv.len]
  have hu : u 0 = ↑xs.length := by
    simp [u, t, Finsupp.update_apply, show 0 ≠ b - 1 by omega, zero]
  have four : u 4 = 8 := by simp [u]
  have pv : v 1 = ↑b := by
    simp [v, u, t, d, Finsupp.update_apply, show 1 ≠ b - 1 by omega, pa]
  have stride : v 4 = 8 := by simp [v, Finsupp.update_apply, four]
  have c : Path P 8 (rate w) (e + 27) m (e + 28) a 1 := by
    refine .one (h.fetch 27 (.const 2 1) rfl) rfl rfl ?_
    change 4 ≤ rate w
    unfold rate; omega
  have sub : Path P 8 (rate w) (e + 28) a (e + 29) d 1 := by
    refine .one (h.fetch 28 (.sub 3 1 2) rfl) rfl ?_ ?_
    · have eq : a 1 - a 2 = ↑(b - 1) := by rw [pa, one]; omega
      simp only [CVPMachine.RAM.Instr.exec, eq, d]
    · change 6 + bits (a 1) + bits (a 2) ≤ _
      rw [pa, one]
      change 6 + b.size + 1 ≤ rate w
      have := h.size (show b ≤ limit xs.length by omega)
      unfold rate; omega
  have put : Path P (limit xs.length) (rate w) (e + 29) d (e + 30) t 1 := by
    refine .store (h.fetch 29 (.store 3 0) rfl) addr low ?_
    change 3 + bits (d 3) + bits (d 0) ≤ _
    rw [addr, zero]
    change 3 + (b - 1).size + xs.length.size ≤ rate w
    have := h.size low.le
    unfold rate; omega
  have eight : Path P 8 (rate w) (e + 30) t (e + 31) u 1 := by
    refine .one (h.fetch 30 (.const 4 8) rfl) rfl rfl ?_
    change 8 ≤ rate w
    unfold rate; omega
  have count : Path P 8 (rate w) (e + 31) u (e + 32) v 1 := by
    refine .one (h.fetch 31 (.sub 5 0 4) rfl) rfl ?_ ?_
    · simp only [CVPMachine.RAM.Instr.exec, hu, four, v]
    · change 7 + bits (u 0) + bits (u 4) ≤ _
      rw [hu, four]
      change 7 + xs.length.size + 4 ≤ rate w
      unfold rate; omega
  have dest : Path P 8 (rate w) (e + 32) v (e + 33) q 1 := by
    refine .one (h.fetch 32 (.add 6 1 4) rfl) rfl ?_ ?_
    · simp [CVPMachine.RAM.Instr.exec, pv, stride, q]
    · change 8 + bits (v 1) + bits (v 4) ≤ _
      rw [pv, stride]
      change 8 + b.size + 4 ≤ rate w
      have := h.size (show b ≤ limit xs.length by omega)
      unfold rate; omega
  have nine : Path P 8 (rate w) (e + 33) q (e + 34) r 1 := by
    refine .one (h.fetch 33 (.const 7 9) rfl) rfl rfl ?_
    change 8 ≤ rate w
    unfold rate; omega
  have init := c.seq sub
  have last := ((eight.seq count).seq dest).seq nine
  have bound : 8 ≤ limit xs.length := by omega
  have keep (j : ℕ) (hj : 8 ≤ j) (ne : j ≠ b - 1) : r j = m j := by
    rw [last.frame hj, show t = d.update (b - 1) (d 0) from rfl, Finsupp.update_apply,
      ite_eq_right ne, init.frame hj]
  refine ⟨r, ((init.widen bound).seq put).seq (last.widen bound),
    ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp [r, q, v, Finsupp.update_apply, hu]
  · simp [r, q, Finsupp.update_apply, pv, b]
  · change r 3 = ↑(b - 1)
    simp [r, q, v, u, t, Finsupp.update_apply, show 3 ≠ b - 1 by omega, addr]
  · simp [r, q, v, u, t, d, Finsupp.update_apply, show 2 ≠ b - 1 by omega, one]
  · simp [r, q, v, Finsupp.update_apply]
  · simp [r, q, Finsupp.update_apply, b]
  · simp [r]
  · change r (b - 1) = _
    rw [last.frame (by omega)]
    simp [t, zero]
  · intro j hj hj'
    exact (keep (b + j) (by omega) (by omega)).trans (inv.saved j hj hj')
  · intro j hj hj'
    exact (keep (j + 1) (by omega) (by omega)).trans (inv.source j hj hj')

end CVPBase.RAM.Relocate
