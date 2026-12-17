/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Arithmetic.RowStep

/-! # Complete loop, return, and the charged single-row interface -/

@[expose] public section

namespace CVPBase.Distance.Row
open CVPMachine.Algorithm CVPBase.RAM
variable {P : Program} {e w a b n : ℕ} {m : Memory} {s : ℤ}

/-- Advance both data cursors, decrement the count and return to the loop test. -/
theorem advance (h : Placed P e w) (ready : Ready m a b (n + 1) s)
    (ha : a.size ≤ w) (hb : b.size ≤ w) (hn : (n + 1).size ≤ w) :
    ∃ u, Path P 8 (rate w) (e + 10) m (e + 3) u 4 ∧ Ready u (a + 1) (b + 1) n s := by
  let v := m.update 1 (↑(a + 1))
  let r := v.update 2 (↑(b + 1))
  let u := r.update 0 (↑n)
  have left : Path P 8 (rate w) (e + 10) m (e + 11) v 1 := by
    refine .one (h.fetch 10 (.add 1 1 5) rfl) rfl ?_ ?_
    · simp [CVPMachine.RAM.Instr.exec, ready.row, ready.one, v]
    · change 6 + bits (m 1) + bits (m 5) ≤ rate w
      rw [ready.row, ready.one]
      change 6 + a.size + 1 ≤ rate w
      unfold rate; omega
  have ptr : v 2 = ↑b := by simp [v, Finsupp.update_apply, ready.coeff]
  have inc : v 5 = 1 := by simp [v, Finsupp.update_apply, ready.one]
  have right : Path P 8 (rate w) (e + 11) v (e + 12) r 1 := by
    refine .one (h.fetch 11 (.add 2 2 5) rfl) rfl ?_ ?_
    · simp [CVPMachine.RAM.Instr.exec, ptr, inc, r]
    · change 8 + bits (v 2) + bits (v 5) ≤ rate w
      rw [ptr, inc]
      change 8 + b.size + 1 ≤ rate w
      unfold rate; omega
  have count : r 0 = ↑(n + 1) := by simp [r, v, Finsupp.update_apply, ready.count]
  have one : r 5 = 1 := by simp [r, Finsupp.update_apply, inc]
  have dec : Path P 8 (rate w) (e + 12) r (e + 13) u 1 := by
    refine .one (h.fetch 12 (.sub 0 0 5) rfl) rfl ?_ ?_
    · simp [CVPMachine.RAM.Instr.exec, count, one, u]
    · change 4 + bits (r 0) + bits (r 5) ≤ rate w
      rw [count, one]
      change 4 + (n + 1).size + 1 ≤ rate w
      unfold rate; omega
  have back := jump h 13 3 rfl (by decide) (m := u) (by simp [u, Finsupp.update_apply, one])
  refine ⟨u, ((left.seq right).seq dec).seq back, ?_⟩
  constructor <;> simp [u, r, v, Finsupp.update_apply, ready.sum, ready.one]

/-- On a zero count, square the accumulator and jump back to the caller. -/
theorem finish (h : Placed P e w) (ready : Ready m a b 0 s) (hs : bits s ≤ w) :
    ∃ u, Path P 8 (rate w) (e + 3) m (e + 14) u 3 ∧ u 4 = s ^ 2 := by
  have test : Path P 8 (rate w) (e + 3) m (e + 4) m 1 := branch h ready (by simp)
  let u := m.update 4 (s ^ 2)
  have square : Path P 8 (rate w) (e + 4) m (e + 5) u 1 := by
    refine .one (h.fetch 4 (.mul 4 4 4) rfl) rfl ?_ ?_
    · simp [CVPMachine.RAM.Instr.exec, ready.sum, u, sq]
    · change 10 + (bits (m 4) + 1) * (bits (m 4) + 1) ≤ rate w
      rw [ready.sum]
      exact mul_price hs hs
  have ret := jump h 5 14 rfl le_rfl (m := u) (by simp [u, Finsupp.update_apply, ready.one])
  exact ⟨u, (test.seq square).seq ret, by simp [u]⟩

/-- Read the remaining coordinates and square the completed sum in exactly nine steps per
entry plus three exit steps. -/
theorem loop_path (h : Placed P e w) {A z : Fin n → ℤ} (ready : Ready m a b n s)
    (data : Layout m a b A z) (f : Fits a b w A z s) :
    ∃ u, Path P 8 (rate w) (e + 3) m (e + 14) u (9 * n + 3) ∧
      u 4 = (s + ∑ j, A j * z j) ^ 2 := by
  induction n generalizing m a b s with
  | zero =>
    have hs : bits s ≤ w := Nat.size_le.mpr (by simpa using f.budget)
    simpa using finish h ready hs
  | succ n ih =>
    have hn : (n + 1).size ≤ w := (Nat.size_le_size (Nat.le_add_left ..)).trans f.rowEnd
    have test : Path P 8 (rate w) (e + 3) m (e + 6) m 1 := branch h ready hn
    obtain ⟨v, load, acc⟩ := accumulate h ready data f
    obtain ⟨r, inc, next⟩ := advance h acc
      ((Nat.size_le_size (Nat.le_add_right ..)).trans f.rowEnd)
      ((Nat.size_le_size (Nat.le_add_right ..)).trans f.coeffEnd) hn
    have path := (test.seq load).seq inc
    have la := data.rowLow
    have lb := data.coeffLow
    have keep : Layout r (a + 1) (b + 1) (fun j : Fin n => A j.succ) (fun j => z j.succ) := by
      refine ⟨by omega, by omega, ?_, ?_⟩
      · intro j
        rw [path.frame (by omega),
          show a + 1 + j.val = a + j.succ.val by simp [Fin.val_succ]; omega]
        exact data.row _
      · intro j
        rw [path.frame (by omega),
          show b + 1 + j.val = b + j.succ.val by simp [Fin.val_succ]; omega]
        exact data.coeff _
    obtain ⟨u, tail, out⟩ := ih next keep f.tail
    refine ⟨u, ?_, ?_⟩
    · rw [show 9 * (n + 1) + 3 = 1 + 4 + 4 + (9 * n + 3) by omega]
      exact path.seq tail
    · rw [Fin.sum_univ_succ, ← add_assoc]
      exact out

/-- The two integer arrays need only be resident, with no disjointness
hypothesis between them. They are never written. -/
structure Input {n : ℕ} (m : Memory) (a b : ℕ) (A z : Fin n → ℤ) (t : ℤ) : Prop
    extends Layout m a b A z where
  /-- Number of entries to multiply. -/
  count : m 0 = ↑n
  /-- Base address of the first row entry. -/
  rowPtr : m 1 = ↑a
  /-- Base address of the first coefficient. -/
  coeffPtr : m 2 = ↑b
  /-- Signed target coordinate to subtract from the dot product. -/
  target : m 3 = t

/-- The full row path, including initialization, takes nine steps per column plus six fixed
steps. -/
theorem path_run {A z : Fin n → ℤ} {t : ℤ} {g v : ℕ}
    (place : Structured.At P e (code e)) (input : Input m a b A z t)
    (ha : ∀ j, bits (A j) ≤ g) (hz : ∀ j, bits (z j) ≤ v) (ht : bits t ≤ g) :
    ∃ u, Path P 8 (rate (width e a b n g v)) e m (e + 14) u (9 * n + 6) ∧
      u 4 = ((∑ j, A j * z j) - t) ^ 2 := by
  let w := width e a b n g v
  have h : Placed P e w := ⟨place, by unfold w width; omega⟩
  obtain ⟨r, start, ready⟩ := begin_row h input.count input.rowPtr input.coeffPtr
    input.target (ht.trans (by unfold w width; omega))
  have data : Layout r a b A z :=
    ⟨input.rowLow, input.coeffLow,
      fun j => (start.frame (input.rowLow.trans (Nat.le_add_right ..))).trans (input.row j),
      fun j => (start.frame (input.coeffLow.trans (Nat.le_add_right ..))).trans (input.coeff j)⟩
  obtain ⟨u, loop, result⟩ := loop_path h ready data (fits_initial A z t e a b ha hz ht)
  refine ⟨u, ?_, ?_⟩
  · rw [show 9 * n + 6 = 3 + (9 * n + 3) by omega]; exact start.seq loop
  · rw [result, sub_eq_add_neg, add_comm (-t)]

/-- Return at the next instruction in the caller's own execution, keeping
the original time and peak counters. -/
theorem embedded {A z : Fin n → ℤ} {t : ℤ} {g v : ℕ} {r : State}
    (place : Structured.At P r.pc (code r.pc)) (live : r.halted = false)
    (well : WellFormed r) (input : Input r.mem a b A z t)
    (ha : ∀ j, bits (A j) ≤ g) (hz : ∀ j, bits (z j) ≤ v) (ht : bits t ≤ g) :
    ∃ u, run P (9 * n + 6) r = PMF.pure u ∧ u.pc = r.pc + 14 ∧ u.halted = false ∧
      u.mem 4 = ((∑ j, A j * z j) - t) ^ 2 ∧ (∀ i, 8 ≤ i → u.mem i = r.mem i) ∧
      u.time ≤ r.time + (9 * n + 6) * rate (width r.pc a b n g v) ∧
      u.peak ≤ r.peak + 2 * (u.time - r.time) := by
  obtain ⟨m', path, result⟩ := path_run place input ha hz ht
  obtain ⟨u, law, pc, mem, halt, time⟩ := path.run_eq r rfl rfl live
  refine ⟨u, law, pc, halt, by rw [mem, result], ?_, time, ?_⟩
  · intro i hi
    rw [mem]
    exact path.frame hi
  · exact peak_le_initial_plus_twice_elapsed P _ r u well (by rw [law]; simp)

end CVPBase.Distance.Row
