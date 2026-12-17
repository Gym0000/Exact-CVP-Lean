/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.RAM.RelocateStep

/-!
# Complete path from the original tagged input

The loop has one test and six body instructions per additional tag, then
one final test and a jump to the caller. The header and all tags of the
destination are available at that return position.
-/

@[expose] public section

namespace CVPBase.RAM.Relocate
open CVPMachine.Algorithm

variable {P : Program} {e w i : ℕ} {xs : List Bool} {m : Memory}

/-- Once the loop stops, its prefix covers every original tag. -/
private theorem complete (inv : Carry xs m i) (done : xs.length ≤ i) : Saved xs m := by
  refine ⟨inv.header, fun j => ?_⟩
  rw [inv.copied _ (j.isLt.trans_le done) j.isLt, Nat.add_comm j.val 1]
  exact loadBits_bit xs j

/-- Finish the transfer and return at the first instruction after the fragment. -/
theorem loop {m : Memory} {i : ℕ} (h : Placed P e xs.length w) (inv : Carry xs m i)
    (lo : 8 ≤ i) (hi : i ≤ max 8 xs.length) :
    ∃ r, Path P (limit xs.length) (rate w) (e + 34) m (e + 42) r (7 * (xs.length - i) + 2) ∧
      Pointers xs r ∧ Saved xs r := by
  have test : Path P (limit xs.length) (rate w) (e + 34) m
      (if i < xs.length then e + 36 else e + 35) m 1 := by
    refine .one (h.fetch 34 (.jmpPos 5 (e + 36)) rfl) rfl ?_ ?_
    · have eq : 0 < m 5 ↔ i < xs.length := by rw [inv.left]; omega
      simp only [CVPMachine.RAM.Instr.exec, eq]
    · change 4 + (e + 36).size + bits (m 5) ≤ rate w
      have := (Nat.size_le_size (show e + 36 ≤ e + 42 by omega)).trans h.pc
      have := left_width h inv hi
      unfold rate; omega
  by_cases more : i < xs.length
  · rw [ite_eq_left more] at test
    obtain ⟨u, path, next⟩ := body h inv lo more
    obtain ⟨r, tail, ptr, saved⟩ := loop h next (by omega) (by omega)
    rw [show 7 * (xs.length - i) + 2 = 7 + (7 * (xs.length - (i + 1)) + 2) by omega]
    exact ⟨r, (test.seq path).seq tail, ptr, saved⟩
  rw [ite_eq_right more] at test
  rw [Nat.sub_eq_zero_of_le (by omega : xs.length ≤ i)]
  exact ⟨m, test.seq (jump h 35 42 rfl le_rfl inv.unit), inv.toPointers, complete inv (by omega)⟩
termination_by xs.length - i
decreasing_by omega

/-- Number of instructions executed before returning, excluding any caller halt. -/
def steps (n : ℕ) := bankSteps n + 7 + (7 * (n - 8) + 2)

/-- A relocation path in any enclosing program, at any entry position. -/
theorem path_run (place : Structured.At P e (code e)) (xs : List Bool) :
    ∃ r, Path P (limit xs.length) (rate (width e xs.length)) e (loadBits xs)
      (e + 42) r (steps xs.length) ∧ Pointers xs r ∧ Saved xs r := by
  have h : Placed P e xs.length (width e xs.length) :=
    ⟨place, Nat.le_add_right .., Nat.le_add_left ..⟩
  obtain ⟨u, first, reg⟩ := bank h
  obtain ⟨v, init, inv⟩ := prepare h reg
  obtain ⟨r, finish, ptr, saved⟩ := loop h inv le_rfl (le_max_left ..)
  exact ⟨r, (first.seq init).seq finish, ptr, saved⟩

end CVPBase.RAM.Relocate
