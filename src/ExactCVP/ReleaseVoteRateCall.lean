import ExactCVP.ReleaseVoteEnter
import ExactCVP.ReleaseTilePrice
import ExactCVP.ReleaseLinkRate

/-!
# Cost of a single installed Boolean call

The two variable counts are the header plus payload and the guest time
plus its last observation. They are added in the journal length. Only
the binary width of this length enters the price per simulated step.
-/

namespace CVPRelease.VoteRate

open LinftySVP.Algorithm

variable {F pc n l t u : ℕ}

/-- The end of the majority text dominates its call, readback and branch
targets. The program length itself is allowed in the size parameter. -/
theorem end_bits (pc n : ℕ) :
    addressBits (Repeat.endPC pc n) ≤ addressBits pc + n + 7 := by
  have small : addressBits (56 + 16*n) ≤ n + 6 := by
    apply Nat.size_le.mpr
    rw [pow_add]
    have := Nat.lt_two_pow_self (n := n)
    omega
  have pos : Repeat.endPC pc n = pc + (56 + 16*n) := by
    unfold Repeat.endPC Repeat.testPC Repeat.postPC Repeat.callPC
    omega
  rw [pos]
  have := Clear.bits_add_le pc (56 + 16*n)
  omega

/-- No logical work address needs a pointwise bound. Only the number of
slots reserved by the invocation enters this width. -/
theorem journal_bits (fit : l + 1 ≤ F) (t : ℕ) :
    addressBits (l + 1 + (t + 1)) ≤ addressBits F + addressBits t + 2 := by
  have init : addressBits (l + 1) ≤ addressBits F := Nat.size_le_size fit
  have last : addressBits (t + 1) ≤ addressBits t + 1 := by
    apply Nat.size_le.mpr
    rw [pow_succ]
    have lt : t < 2 ^ addressBits t := Nat.lt_size_self t
    omega
  have := Clear.bits_add_le (l+1) (t+1)
  omega

/-- Installation, the chronological log, simulation, reply extraction and
cleanup, at the actual PC used by the repeated call. The input and time
multipliers are kept separate, even for an empty input or zero guest time. -/
theorem bool_time_le (fit : l + 1 ≤ F)
    (size : 1 + addressBits F + addressBits pc + n + addressBits t ≤ u) :
    BoolCall.time F (Repeat.callPC pc) n l t ≤
      (712*u + 4956) * (l+1) + (17188*u + 79825) * (t+1) := by
  let base := Repeat.callPC pc + 15
  let slots := l + 1 + (t + 1)
  have endPC := end_bits pc n
  have atCall : addressBits (Repeat.callPC pc) ≤ addressBits (Repeat.endPC pc n) :=
    Nat.size_le_size (by unfold Repeat.endPC Repeat.testPC Repeat.postPC; omega)
  have atRead : addressBits (Simulation.boundary base n) ≤ addressBits (Repeat.endPC pc n) :=
    Nat.size_le_size (by
      unfold Simulation.boundary Simulation.stride base Repeat.endPC Repeat.testPC Repeat.postPC
      omega)
  have len : addressBits l ≤ addressBits F := Nat.size_le_size (by omega : l ≤ F)
  have width : addressBits slots ≤ addressBits F + addressBits t + 2 := journal_bits fit t
  have load : 308*(l+1)*(1 + addressBits F + addressBits (Repeat.callPC pc)) ≤
      308*(l+1)*(u+7) := Nat.mul_le_mul_left _ (by omega)
  have log : Guest.logBits F (List.range (l+1)) ≤ (l+1)*(2*u) :=
    (LinkRate.logBits_range_le F l).trans (Nat.mul_le_mul_left _ (by omega))
  have step : Simulation.price F base n slots ≤ 4096 * (2*u+9) := by
    unfold Simulation.price
    omega
  have work : Invoke.allowance F base n t (List.range (l+1)) ≤
      (l+1)*(2*u) + 64*(t+1) + (t+1)*(4096*(2*u+9)) := by
    rw [Invoke.allowance, List.length_range]
    exact Nat.add_le_add (Nat.add_le_add log (by omega)) (Nat.mul_le_mul_left _ step)
  have erase : Verdict.overhead F (Simulation.boundary base n) slots ≤
      200 * ((l+1 + 2*(t+1)) * (2*u+14)) := by
    unfold Verdict.overhead
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by unfold slots; omega) (by omega))
  have read : 362 + 4 * addressBits F + 7*t ≤ (369 + 4*u)*(t+1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
    omega
  rw [BoolCall.time, Verdict.allowance, List.length_range]
  refine (Nat.add_le_add load (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left 2 work) read) erase)).trans_eq ?_
  ring

/-- The physical fuel for installation, simulation and the variable tail
fits inside the same clock allowance. -/
theorem bool_steps_le_time (F pc n l t : ℕ) :
    BoolCall.steps l t ≤ BoolCall.time F pc n l t := by
  have setup : Install.ticks (l+1) ≤ 308*(l+1)*(1 + addressBits F + addressBits pc) := by
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (by omega))
    unfold Install.ticks
    omega
  have tail (j b : ℕ) : Verdict.steps j ≤ Verdict.overhead F b j := by
    rw [Verdict.steps_eq, Verdict.overhead]
    refine le_trans ?_ (Nat.mul_le_mul_left 200 (Nat.le_mul_of_pos_right _ (by omega)))
    omega
  apply Nat.add_le_add setup
  rw [Verdict.fuel, Verdict.allowance, List.length_range]
  exact Nat.add_le_add ((LinkRate.ticks_le_allowance F (pc+15) n t (List.range (l+1))).trans
    (by omega)) (tail _ _)

/-- The initial five, the four loop instructions and the final six
instructions are all covered, including when there are no repetitions. -/
theorem repeat_steps_le_time (F p pc n l t L : ℕ) :
    Repeat.steps l t L ≤ Repeat.time F p pc n l t L := by
  have one := bool_steps_le_time F (Repeat.callPC pc) n l t
  have iter := Nat.mul_le_mul_left L (Nat.add_le_add one
    (show 4 ≤ Repeat.overhead pc p L by unfold Repeat.overhead; omega))
  rw [Repeat.steps, Repeat.loopTicks, ← Nat.add_assoc, Repeat.time]
  exact Nat.add_le_add (Nat.add_le_add (by unfold Repeat.entryCost Repeat.setupCost; omega)
    iter) (by unfold Repeat.finishBudget; omega)

#print axioms end_bits
#print axioms journal_bits
#print axioms bool_time_le
#print axioms bool_steps_le_time
#print axioms repeat_steps_le_time

end CVPRelease.VoteRate
