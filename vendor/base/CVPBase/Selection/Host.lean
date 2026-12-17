/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Selection.Scan

/-!
# A concrete caller for the score scan

On entry cell 8 holds the row count and cell 9 points at contiguous integer
scores starting at address 12 or higher. The caller reloads the winner
through the returned pointer into cell 10. It writes the zero-based row
index to cell 11. No register is assumed to be initially zero.
-/

@[expose] public section

namespace CVPBase.Selection.Program
open CVPMachine.Algorithm
open CVPBase.RAM

/-- Load the length and base, run the scan, read back the winner and halt. -/
def host : Program :=
  [.const 7 0, .add 0 8 7, .add 1 9 7] ++ code 3 ++
  [.load 10 3, .sub 11 3 9, .halt]

/-- The complete caller has 21 instructions for every input length. -/
@[simp] theorem host_length : host.length = 21 := rfl

/-- The scanner starts after the three setup instructions in the host. -/
theorem host_placed {w : ℕ} (hw : (3 + 15 : ℕ).size ≤ w) : Placed host 3 w := by
  refine ⟨?_, hw⟩
  unfold host
  exact ((Structured.At.self _).left).right

/-- The caller's input occupies disjoint addresses from the working registers. -/
structure Table (m : Memory) (b : ℕ) (x : ℤ) (xs : List ℤ) : Prop where
  /-- Keep the score table disjoint from the caller's twelve registers. -/
  low : 12 ≤ b
  /-- Cell 8 holds the full length, including the head. -/
  count : m 8 = ↑(xs.length + 1)
  /-- Cell 9 supplies the base used both by the scan and index conversion. -/
  base : m 9 = ↑b
  /-- The base points at the original nonempty sequence of scores. -/
  scores : ScoresAt m b (x :: xs)

variable {m : Memory} {b w : ℕ} {x : ℤ} {xs : List ℤ}

/-- Load the row count and base address from the caller while preserving the score table. -/
theorem prepare (table : Table m b x xs) (hw : (b + xs.length).size ≤ w) :
    ∃ u, Path host 8 (rate w) 0 m 3 u 3 ∧ Input u b x xs := by
  let v := m.update 7 0
  let r := v.update 0 (↑(xs.length + 1))
  let u := r.update 1 (↑b)
  have clear : Path host 8 (rate w) 0 m 1 v 1 := by
    refine .one (i := .const 7 0) rfl rfl rfl ?_
    change 4 ≤ 16 + 2 * w
    omega
  have count : v 8 = ↑(xs.length + 1) := clear.frame le_rfl |>.trans table.count
  have zero : v 7 = 0 := by simp [v]
  have low := table.low
  have initCount : Path host 8 (rate w) 1 v 2 r 1 := by
    refine .one (i := .add 0 8 7) rfl rfl ?_ ?_
    · simp [CVPMachine.RAM.Instr.exec, count, zero, r]
    · change 8 + bits (v 8) + bits (v 7) ≤ 16 + 2 * w
      rw [count, zero]
      change 8 + (xs.length + 1).size + 0 ≤ _
      have : (xs.length + 1).size ≤ w :=
        (Nat.size_le_size (by omega : xs.length + 1 ≤ b + xs.length)).trans hw
      omega
  have addr : r 9 = ↑b := ((clear.seq initCount).frame (by decide : 8 ≤ 9)).trans table.base
  have zr : r 7 = 0 := by simp [r, Finsupp.update_apply, zero]
  have initBase : Path host 8 (rate w) 2 r 3 u 1 := by
    refine .one (i := .add 1 9 7) rfl rfl ?_ ?_
    · simp [CVPMachine.RAM.Instr.exec, addr, zr, u]
    · change 9 + bits (r 9) + bits (r 7) ≤ 16 + 2 * w
      rw [addr, zr]
      change 9 + b.size + 0 ≤ _
      have : b.size ≤ w := (Nat.size_le_size (Nat.le_add_right ..)).trans hw
      omega
  have path := (clear.seq initCount).seq initBase
  exact ⟨u, path, by
    refine ⟨by omega, ?_, ?_, table.scores.keep (by omega) path⟩ <;>
      simp [u, r, Finsupp.update_apply]⟩

/-- The result is consumed by actual indirect addressing and subtraction. -/
theorem readback (data : ScoresAt m b (x :: xs)) (base : m 9 = ↑b)
    (win : Winner m b (firstMin x xs)) (hw : (b + xs.length).size ≤ w)
    (scores : ∀ y ∈ x :: xs, bits y ≤ w) :
    ∃ u, Path host 12 (rate w) 18 m 20 u 2 ∧
      u 10 = (firstMin x xs).2 ∧ u 11 = ↑(firstMin x xs).1 := by
  let pair := firstMin x xs
  have present : (x :: xs)[pair.1]? = some pair.2 := (firstMin_spec x xs).1
  obtain ⟨hi, val⟩ := List.getElem?_eq_some_iff.mp present
  have loc : (b + pair.1).size ≤ w :=
    (Nat.size_le_size (by simp only [List.length_cons] at hi; omega :
      b + pair.1 ≤ b + xs.length)).trans hw
  have hv : bits pair.2 ≤ w := scores _ (val ▸ List.getElem_mem hi)
  have ptr : m 3 = ↑(b + pair.1) := win.pointer
  have read : m (m 3).toNat = pair.2 := by
    rw [ptr, Int.toNat_natCast]
    exact data _ _ present
  let v := m.update 10 pair.2
  let u := v.update 11 (↑pair.1)
  have first : Path host 12 (rate w) 18 m 19 v 1 := by
    refine .one (i := .load 10 3) rfl rfl ?_ ?_
    · simp only [CVPMachine.RAM.Instr.exec, read, v]
    · change 7 + bits (m 3) + bits (m (m 3).toNat) ≤ 16 + 2 * w
      rw [read, ptr]
      change 7 + (b + pair.1).size + bits pair.2 ≤ _
      omega
  have r₃ : v 3 = ↑(b + pair.1) := by simp [v, Finsupp.update_apply, ptr]
  have r₉ : v 9 = ↑b := by simp [v, Finsupp.update_apply, base]
  have second : Path host 12 (rate w) 19 v 20 u 1 := by
    refine .one (i := .sub 11 3 9) rfl rfl ?_ ?_
    · simp [CVPMachine.RAM.Instr.exec, r₃, r₉, u]
    · change 11 + bits (v 3) + bits (v 9) ≤ 16 + 2 * w
      rw [r₃, r₉]
      change 11 + (b + pair.1).size + b.size ≤ _
      have : b.size ≤ w := (Nat.size_le_size (Nat.le_add_right ..)).trans hw
      omega
  exact ⟨u, first.seq second, by simp [u, v, pair, Finsupp.update_apply], by simp [u, pair]⟩

/-- Worst-case step budget, including setup, pointer readback and halt. -/
def fuel (tailLength : ℕ) := 9 * tailLength + 13

/-- Bound on charged bit time, for a table of `tailLength + 1` scores. -/
def costBound (base tailLength scoreBits : ℕ) :=
  (9 * tailLength + 12) * rate (widthBound 3 base tailLength scoreBits) + 1

/-- Correctness of the complete caller in the original RAM semantics.
The bound depends on the maximum score width and the actual address width. -/
theorem host_correct (table : Table m b x xs) {v : ℕ}
    (scores : ∀ y ∈ x :: xs, bits y ≤ v) :
    ∃ t, run host (fuel xs.length) (init m) = PMF.pure t ∧ t.halted = true ∧
      t.mem 10 = (firstMin x xs).2 ∧ t.mem 11 = ↑(firstMin x xs).1 ∧
      (∀ a, 12 ≤ a → t.mem a = m a) ∧
      t.time ≤ costBound b xs.length v ∧ t.peak ≤ space m + 2 * t.time := by
  let w := widthBound 3 b xs.length v
  have hw : (b + xs.length).size ≤ w := le_max_of_le_right (le_max_left ..)
  have bound : ∀ y ∈ x :: xs, bits y ≤ w :=
    fun y hy => le_max_of_le_left (scores y hy)
  obtain ⟨u, start, ready⟩ := prepare table hw
  have place : Placed host 3 w := host_placed (le_max_of_le_right (le_max_right ..))
  obtain ⟨r, j, hj, trace, winner⟩ := scan_path place ready hw bound
  have beforeReturn := start.seq trace
  have keep := table.scores.keep (by have := table.low; omega) beforeReturn
  have saved : r 9 = ↑b := (beforeReturn.frame (by decide : 8 ≤ 9)).trans table.base
  obtain ⟨s, back, value, index⟩ := readback keep saved winner hw bound
  have allSteps := (beforeReturn.widen (by decide : 8 ≤ 12)).seq back
  obtain ⟨t, law, halt, mem, elapsed, peak⟩ :=
    allSteps.halt (by rfl) (fuel := fuel xs.length) (by unfold fuel; omega)
  refine ⟨t, law, halt, mem.symm ▸ value, mem.symm ▸ index, ?_, ?_, peak⟩
  · intro a ha
    rw [mem]
    exact allSteps.frame ha
  · exact elapsed.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (by omega : 3 + j + 2 ≤ 9 * xs.length + 12)) 1)

/-- A nonempty score stream with an explicit base can always be placed.
Two different score cells may store the same value, including zero. -/
noncomputable def pack (base : ℕ) (xs : List ℤ) : Memory :=
  ((∑ i : Fin xs.length, Finsupp.single (base + i.val) xs[i]).update
    8 (↑xs.length)).update 9 (↑base)

/-- A packed nonempty list meets the host input contract at any base address at least 12. -/
theorem table_pack (b : ℕ) (hb : 12 ≤ b) (x : ℤ) (xs : List ℤ) :
    Table (pack b (x :: xs)) b x xs := by
  classical
  refine ⟨hb, by simp [pack, Finsupp.update_apply], by simp [pack], ?_⟩
  intro i y he
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp he
  have h₈ : b + i ≠ 8 := by omega
  have h₉ : b + i ≠ 9 := by omega
  simp only [pack, Finsupp.update_apply, h₈, h₉, ↓reduceIte, Finset.sum_apply']
  rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin (x :: xs).length)]
  · simp
  · intro j _ h
    exact Finsupp.single_eq_of_ne (by
      intro eq
      apply h
      exact Fin.ext (Nat.add_left_cancel eq.symm))
  · simp

end CVPBase.Selection.Program
