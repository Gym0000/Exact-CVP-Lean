/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.RAM.InputSpace
public import CVPBase.RAM.RelocateLoop

/-!
# A charged entry point from raw bit strings

The embedded program frees the low register bank and returns with the
length and pointers needed for a decoder. A terminating host supplies
explicit resource bounds, including the space occupied by the input.
-/

@[expose] public section

namespace CVPBase.RAM.Relocate
open CVPMachine.Algorithm

/-- A live caller at any entry position receives the protected input and
its addresses. The clock and space counters continue from the given state. -/
theorem embedded {P : Program} {s : State} {xs : List Bool}
    (place : Structured.At P s.pc (code s.pc)) (live : s.halted = false)
    (well : WellFormed s) (input : s.mem = loadBits xs) :
    ∃ t, run P (steps xs.length) s = PMF.pure t ∧ t.pc = s.pc + 42 ∧ t.halted = false ∧
      Pointers xs t.mem ∧ Saved xs t.mem ∧
      (∀ a, limit xs.length ≤ a → t.mem a = s.mem a) ∧
      t.time ≤ s.time + steps xs.length * rate (width s.pc xs.length) ∧
      t.peak ≤ s.peak + 2 * (t.time - s.time) := by
  obtain ⟨m, path, ptr, saved⟩ := path_run place xs
  obtain ⟨t, law, pc, mem, halt, time⟩ := path.run_eq s rfl input live
  refine ⟨t, law, pc, halt, mem.symm ▸ ptr, mem.symm ▸ saved, ?_, time, ?_⟩
  · intro a ha
    rw [mem, input]; exact path.frame ha
  · exact peak_le_initial_plus_twice_elapsed P _ s t well (by rw [law]; simp)

/-- The whole program consists of the returning fragment and one halt. -/
def host : Program := code 0 ++ [.halt]

/-- The standalone code size is independent of the input. -/
@[simp] theorem host_length : host.length = 43 := rfl

/-- Explicit log-cost time bound, including the halt. -/
def cost (n : ℕ) := (7 * n + 27) * (8 * n.size + 128) + 1

/-- A constant setup cost and at most seven additional steps per input bit. -/
theorem steps_le (n : ℕ) : steps n ≤ 7 * n + 27 := by
  unfold steps bankSteps
  split <;> omega

/-- Width of the actual input and the final cursor suffice for the host. -/
theorem charge_le (n : ℕ) : steps n * rate (width 0 n) + 1 ≤ cost n := by
  have hw : width 0 n ≤ 6 + n.size + 6 := width_le 0 n
  exact Nat.add_le_add_right (Nat.mul_le_mul (steps_le n) (show rate (width 0 n) ≤
    8 * n.size + 128 by unfold rate; omega)) 1

/-- Start the machine on the original length and tagged bits, then halt.
The output buffer is disjoint from the scratch bank. Its mathematical
readback uses its saved length. A subsequent decoder must pay for its reads. -/
theorem host_correct (xs : List Bool) {fuel : ℕ} (room : steps xs.length + 1 ≤ fuel) :
    ∃ t, execute host xs fuel = PMF.pure t ∧ t.halted = true ∧
      Pointers xs t.mem ∧ Saved xs t.mem ∧ observe (base xs.length) t.mem = xs ∧
      t.time ≤ cost xs.length ∧
      t.peak ≤ (xs.length + 1) * (xs.length.size + 3) + 2 * t.time := by
  have place : Structured.At host 0 (code 0) := (Structured.At.self host).left
  obtain ⟨m, path, ptr, saved⟩ := path_run place xs
  obtain ⟨t, law, halt, mem, time, peak⟩ := path.halt (by rfl) room
  refine ⟨t, law, halt, mem.symm ▸ ptr, mem.symm ▸ saved, by rw [mem, saved.read],
    time.trans (charge_le _), peak.trans (Nat.add_le_add_right (space_loadBits xs) _)⟩

end CVPBase.RAM.Relocate
