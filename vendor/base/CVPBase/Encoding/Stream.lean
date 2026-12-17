/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Encoding.StreamLoop

/-!
# Embedded integer stream decoder

The caller supplies only the address, the total bit length and the actual
tags. The field boundaries and the number of records are proof data. The
machine obtains both by scanning the input.
-/

@[expose] public section

namespace CVPBase.IntegerStream
open CVPMachine.Algorithm CVPBase.RAM CVPBase.Encoding

/-- Charge parameter for a stream ending at stop with at most k magnitude bits
per complete field. The number of fields contributes only through addresses. -/
def width (e stop k : ℕ) := (e + 46).size + stop.size + k

/-- Initialization and finalization included, with a separate halt left to the caller. -/
def steps (n : ℕ) := 13 * n + 10

variable {P : Program} {e a n w k : ℕ} {m : Memory}
  {fs : List Signed} {xs tail : List Bool}

private theorem start (h : Placed P e (a + n) w) (ptr : m 1 = ↑a) (len : m 0 = ↑n) :
    ∃ r, Path P 12 (rate w) e m (e + 3) r 3 ∧ Stable (a + n) 30 r ∧ r 1 = ↑a := by
  let u := m.update 6 (↑(a + n))
  let v := u.update 7 30
  let r := v.update 8 1
  have stop : Path P 12 (rate w) e m (e + 1) u 1 := by
    refine .one (h.fetch 0 (.add 6 1 0) rfl) rfl ?_ ?_
    · simp [CVPMachine.RAM.Instr.exec, ptr, len, u]
    · change 5 + bits (m 1) + bits (m 0) ≤ _
      rw [ptr, len]
      change 5 + a.size + n.size ≤ rate w
      have := h.size (Nat.le_add_right a n)
      have := h.size (Nat.le_add_left n a)
      unfold rate; omega
  have dest : Path P 12 (rate w) (e + 1) u (e + 2) v 1 := by
    refine .one (h.fetch 1 (.const 7 30) rfl) rfl rfl ?_
    change 9 ≤ rate w
    unfold rate; omega
  have unit : Path P 12 (rate w) (e + 2) v (e + 3) r 1 := by
    refine .one (h.fetch 2 (.const 8 1) rfl) rfl rfl ?_
    change 6 ≤ rate w
    unfold rate; omega
  refine ⟨r, (stop.seq dest).seq unit, ⟨?_, ?_, ?_⟩, ?_⟩
  all_goals simp [r, v, u, Finsupp.update_apply, ptr]

/-- The complete deterministic path. The only required separation is between
the actual output range and the input. The input may end in a partial field. -/
theorem path_run (place : Structured.At P e (code e)) (ptr : m 1 = ↑a)
    (len : m 0 = ↑xs.length) (input : Slice m a xs) (gap : 30 + fs.length ≤ a)
    (wire : xs = pack fs ++ tail) (ending : tail = [] ∨ Truncated tail)
    (small : ∀ f ∈ fs, f.digits.length ≤ k) :
    ∃ r j, j ≤ steps xs.length ∧
      Path P (30 + fs.length) (rate (width e (a + xs.length) k)) e m (e + 46) r j ∧
      Exit (a + xs.length) (30 + fs.length) tail r ∧ Stored 30 (fs.map Signed.integer) r ∧
      ∀ b, 12 ≤ b → b < 30 → r b = m b := by
  let w := width e (a + xs.length) k
  have h : Placed P e (a + xs.length) w :=
    ⟨place, by unfold w width; omega, by unfold w width; omega⟩
  obtain ⟨u, init, s, next⟩ := start h ptr len
  have raw := input.keep init (by omega)
  rw [wire] at raw
  have fit : ∀ f ∈ fs, f.digits.length ≤ w :=
    fun f hf => (small f hf).trans (Nat.le_add_left ..)
  obtain ⟨r, j, bound, path, done, table, keep⟩ :=
    loop h s next le_rfl gap (by rw [wire]) raw fit ending
  rw [← wire] at bound
  have all := (init.widen (by omega)).seq path
  exact ⟨r, _, by unfold steps; omega, all, done, table,
    fun b low high => (keep b low high).trans (init.frame low)⟩

/-- The actual state and clock after parsing a slice. Scratch registers
12 through 29 and all cells at or above the returned write cursor are preserved. -/
theorem embedded {s : State} (place : Structured.At P s.pc (code s.pc))
    (live : s.halted = false) (well : WellFormed s) (ptr : s.mem 1 = ↑a)
    (len : s.mem 0 = ↑xs.length) (input : Slice s.mem a xs) (gap : 30 + fs.length ≤ a)
    (wire : xs = pack fs ++ tail) (ending : tail = [] ∨ Truncated tail)
    (small : ∀ f ∈ fs, f.digits.length ≤ k) :
    ∃ t j, j ≤ steps xs.length ∧ run P j s = PMF.pure t ∧
      t.pc = s.pc + 46 ∧ t.halted = false ∧ Exit (a + xs.length) (30 + fs.length) tail t.mem ∧
      Stored 30 (fs.map Signed.integer) t.mem ∧
      (∀ b, 12 ≤ b → b < 30 → t.mem b = s.mem b) ∧
      (∀ b, 30 + fs.length ≤ b → t.mem b = s.mem b) ∧
      t.time ≤ s.time + steps xs.length * rate (width s.pc (a + xs.length) k) ∧
      t.peak ≤ s.peak + 2 * (t.time - s.time) := by
  obtain ⟨r, j, bound, path, done, table, keep⟩ :=
    path_run place ptr len input gap wire ending small
  obtain ⟨t, law, pc, mem, halt, time⟩ := path.run_eq s rfl rfl live
  refine ⟨t, j, bound, law, pc, halt, mem.symm ▸ done, mem.symm ▸ table, ?_, ?_,
    time.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ bound) _), ?_⟩
  · intro b low high
    rw [mem]; exact keep _ low high
  · intro b hb
    rw [mem]; exact path.frame hb
  · exact peak_le_initial_plus_twice_elapsed P j s t well (by rw [law]; simp)

end CVPBase.IntegerStream
