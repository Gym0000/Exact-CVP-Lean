/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Selection.Scan

/-!
# Selecting from a completed score table

The producer leaves the base address in cell 26 and the number of scores
in cell 27. The fragment reloads both values after the producer has finished
using registers 0 through 7. It returns the score and the zero-based index
in registers 2 and 3, preserving every cell from address 8 onwards.
-/

@[expose] public section

namespace CVPBase.Selection.Finish

open CVPMachine.Algorithm CVPBase.RAM

/-- Reload the saved table parameters, scan the scores and subtract the base
address from the winning pointer before returning to the caller. -/
def code (e : ℕ) : Program :=
  [.const 7 0, .add 0 27 7, .add 1 26 7] ++ Program.code (e + 3) ++ [.sub 3 3 26]

/-- The caller resumes immediately after the 19 instructions of the fragment. -/
@[simp] theorem code_length (e : ℕ) : (code e).length = 19 := rfl

variable {P : Program} {e base w : ℕ} {mem : Memory} {x : ℤ} {xs : List ℤ}

private theorem prepare (place : Structured.At P e (code e))
    (addr : mem 26 = ↑base) (count : mem 27 = ↑(xs.length + 1))
    (low : 30 ≤ base) (data : Program.ScoresAt mem base (x :: xs))
    (width : (base + xs.length).size ≤ w) :
    ∃ u, Path P 8 (Program.rate w) e mem (e + 3) u 3 ∧ Program.Input u base x xs := by
  let v := mem.update 7 0
  let r := v.update 0 (↑(xs.length + 1))
  let u := r.update 1 (↑base)
  have clear : Path P 8 (Program.rate w) e mem (e + 1) v 1 := by
    refine .one (i := .const 7 0) (place 0 (by simp)) rfl rfl ?_
    change 4 ≤ 16 + 2 * w
    omega
  have length : v 27 = ↑(xs.length + 1) := (clear.frame (by decide : 8 ≤ 27)).trans count
  have zero : v 7 = 0 := by simp [v]
  have loadCount : Path P 8 (Program.rate w) (e + 1) v (e + 2) r 1 := by
    refine .one (i := .add 0 27 7) (place 1 (by simp)) rfl ?_ ?_
    · simp [CVPMachine.RAM.Instr.exec, length, zero, r]
    · change 9 + bits (v 27) + bits (v 7) ≤ 16 + 2 * w
      rw [length, zero]
      change 9 + (xs.length + 1).size + 0 ≤ _
      have : (xs.length + 1).size ≤ w :=
        (Nat.size_le_size (by omega : xs.length + 1 ≤ base + xs.length)).trans width
      omega
  have saved : r 26 = ↑base := ((clear.seq loadCount).frame (by decide : 8 ≤ 26)).trans addr
  have zr : r 7 = 0 := by simp [r, Finsupp.update_apply, zero]
  have loadBase : Path P 8 (Program.rate w) (e + 2) r (e + 3) u 1 := by
    refine .one (i := .add 1 26 7) (place 2 (by simp)) rfl ?_ ?_
    · simp [CVPMachine.RAM.Instr.exec, saved, zr, u]
    · change 10 + bits (r 26) + bits (r 7) ≤ 16 + 2 * w
      rw [saved, zr]
      change 10 + base.size + 0 ≤ _
      have : base.size ≤ w := (Nat.size_le_size (Nat.le_add_right ..)).trans width
      omega
  have path := (clear.seq loadCount).seq loadBase
  refine ⟨u, path, by omega, ?_, ?_, data.keep (by omega) path⟩ <;>
    simp [u, r, Finsupp.update_apply]

/-- Selection from a nonempty table, including the three setup instructions and
the final subtraction. The path writes only registers 0 through 7, so the saved
base, the length and the entire score table survive the call. -/
theorem path_run (place : Structured.At P e (code e))
    (addr : mem 26 = ↑base) (count : mem 27 = ↑(xs.length + 1))
    (low : 30 ≤ base) (data : Program.ScoresAt mem base (x :: xs))
    (target : (e + 19).size ≤ w) (width : (base + xs.length).size ≤ w)
    (scores : ∀ y ∈ x :: xs, bits y ≤ w) :
    ∃ u k, k ≤ 9 * xs.length + 11 ∧ Path P 8 (Program.rate w) e mem (e + 19) u k ∧
      u 2 = (firstMin x xs).2 ∧ u 3 = ↑(firstMin x xs).1 := by
  obtain ⟨v, start, input⟩ := prepare place addr count low data width
  have placed : Program.Placed P (e + 3) w := by
    refine ⟨?_, (Nat.size_le_size (by omega : e + 3 + 15 ≤ e + 19)).trans target⟩
    unfold code at place
    exact place.left.right
  obtain ⟨r, j, hj, scan, win⟩ := Program.scan_path placed input width scores
  have before := start.seq scan
  have saved : r 26 = ↑base := (before.frame (by decide : 8 ≤ 26)).trans addr
  let i := (firstMin x xs).1
  have ptr : r 3 = ↑(base + i) := win.pointer
  have valid : i < (x :: xs).length :=
    (List.getElem?_eq_some_iff.mp (firstMin_spec x xs).1).choose
  have loc : (base + i).size ≤ w :=
    (Nat.size_le_size (Nat.add_le_add_left (Nat.le_of_lt_succ valid) base)).trans width
  have back : Path P 8 (Program.rate w) (e + 18) r (e + 19) (r.update 3 ↑i) 1 := by
    refine .one (i := .sub 3 3 26) (place 18 (by simp)) rfl ?_ ?_
    · simp [CVPMachine.RAM.Instr.exec, ptr, saved]
    · change 10 + bits (r 3) + bits (r 26) ≤ 16 + 2 * w
      rw [ptr, saved]
      change 10 + (base + i).size + base.size ≤ _
      have : base.size ≤ w := (Nat.size_le_size (Nat.le_add_right ..)).trans width
      omega
  refine ⟨_, 3 + j + 1, by omega, before.seq back, ?_, ?_⟩ <;>
    simp [Finsupp.update_apply, win.score, i]

end CVPBase.Selection.Finish
