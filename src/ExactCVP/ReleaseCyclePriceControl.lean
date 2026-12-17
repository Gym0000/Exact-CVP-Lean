import ExactCVP.ReleaseCycleRun
import ExactCVP.ReleaseVoteRate

/-!
# Costs outside the linked vote

The loop head is 82 instructions past the entry PC. A visit executes the
test, constructs the query, votes, updates the cursor and jumps back.
There is one further test at the leaf, even at depth zero. The decomposition
below pairs the query and vote in the order used by `VoteRate.padded_rate`.
-/

namespace CVPRelease.CyclePrice

open LinftySVP.Algorithm CVP.Checks.AVW.Minimum
open Adaptive (Charge)
open VoteEnter (guestCharge charge window)

private theorem regroup (test entry guest leave : ℕ) :
    test + entry + guest + leave = (test + leave) + (guest + entry) := by omega

/-- Exact accounting before any inequalities. Both counters use the same
number of visits. Only the query and vote depend on the service charge. -/
theorem cap_eq (Z : Program) (pc N h base p F : ℕ) (T : ℕ → ℕ) :
    let P := padSize N h
    let v := Cycle.votePC (pc+82)
    let i := WalkInit.charge N h p F pc
    let x := Cycle.add (Cycle.testCap (pc+82) Z.length) (Cycle.leave (pc+82) h P)
    let y := Cycle.add (Cycle.testCap (pc+82) Z.length)
      (WalkFinish.budget h base P (Cycle.finishPC (pc+82) Z.length))
    let e := charge (window h P p) v P
    let g := guestCharge Z T (Signed.precision h) F p v P
    Cycle.cap Z pc N h base p F T =
      ⟨i.ticks + (28*h * (x.ticks + (g.ticks + e.ticks)) + y.ticks),
       i.time + (28*h * (x.time + (g.time + e.time)) + y.time)⟩ := by
  intro P v i x y e g
  let t := Cycle.testCap (pc+82) Z.length
  let l := Cycle.leave (pc+82) h P
  change Charge.mk (i.ticks + (28*h * (t.ticks + e.ticks + g.ticks + l.ticks) + y.ticks))
    (i.time + (28*h * (t.time + e.time + g.time + l.time) + y.time)) = _
  rw [regroup t.ticks e.ticks g.ticks l.ticks, regroup t.time e.time g.time l.time]
  rfl

theorem head_bits (pc : ℕ) : addressBits (pc+82) ≤ addressBits pc + 8 :=
  (Clear.bits_add_le pc 82).trans_eq (by rw [show addressBits 82 = 7 by decide])

theorem vote_bits (pc : ℕ) :
    addressBits (Cycle.votePC (pc+82)) ≤ addressBits pc + 9 := by
  rw [show Cycle.votePC (pc+82) = pc+202 by unfold Cycle.votePC; omega]
  exact (Clear.bits_add_le pc 202).trans_eq (by rw [show addressBits 202 = 8 by decide])

/-- The 234-instruction fixed part of the loop and the 16-instruction
stride are charged in the absolute destination of every head test. -/
theorem finish_bits (pc n : ℕ) :
    addressBits (Cycle.finishPC (pc+82) n) ≤ addressBits pc + n + 10 := by
  have offset : addressBits (316 + 16*n) ≤ n+9 := by
    apply Nat.size_le.mpr
    rw [pow_add]
    have := Nat.lt_two_pow_self (n := n)
    omega
  rw [show Cycle.finishPC (pc+82) n = pc + (316 + 16*n) by unfold Cycle.finishPC; omega]
  exact (Clear.bits_add_le _ _).trans (by omega)

/-- Here and below `H` bounds height, `B` bounds padded side width,
`f,c` are bank and entry PC widths and `n` is guest text length. -/
def initFactor (H B f c : ℕ) : ℕ :=
  40000 * Nat.pow (f+c+9) 3 * Nat.pow (H+B+f+1) 3

def controlFactor (H B c n : ℕ) : ℕ :=
  (11 + (c+n+10)) + (57 * (28 + Nat.pow (H+10*B+17) 2) + (9+(c+8)+B))

def terminalFactor (H B f c n : ℕ) : ℕ :=
  let a := f + 2*B + (c+n+10)
  (11 + (c+n+10)) + (1 + 3*a + Nat.pow (H+a+6) 2) * 38

variable {N h P base p F H B : ℕ}

private theorem log_le (a : ℕ) : a.log2 ≤ addressBits a := by
  by_cases ha : a = 0
  · subst a
    decide
  · exact (Nat.lt_size.mpr (Nat.log2_self_le ha)).le

/-- Uniform over all wire pointers below the bank. There is no condition
relating the program's placement to any of the data pointers. -/
theorem init_le (pc : ℕ) (hp : p ≤ F) (hh : h ≤ H) (side : (padSize N h).size ≤ B) :
    let i := WalkInit.charge N h p F pc
    let I := initFactor H B (addressBits F) (addressBits pc)
    i.time ≤ I ∧ i.ticks ≤ I := by
  have addr : (max p (pc+82)).log2 + 1 ≤ addressBits F + addressBits pc + 9 := by
    have le := log_le (max p (pc+82))
    rcases le_total p (pc+82) with e | e
    · rw [max_eq_right e] at le ⊢
      have := head_bits pc
      omega
    · rw [max_eq_left e] at le ⊢
      have : addressBits p ≤ addressBits F := Nat.size_le_size hp
      omega
  have size : WalkInit.sizeParam h (padSize N h) F ≤ H+B+addressBits F+1 := by
    have a : (padSize N h).log2 ≤ B := (log_le _).trans side
    have := log_le F
    unfold WalkInit.sizeParam
    omega
  have bill := (WalkInit.time_le_fixed N h p F pc).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left 40000 (Nat.pow_le_pow_left addr 3))
      (Nat.pow_le_pow_left size 3))
  refine ⟨bill, le_trans ?_ bill⟩
  exact Nat.le_mul_of_pos_left _ (Nat.add_pos_left (Nat.add_pos_left (by decide : 0 < 1) _) _)

/-- Dispatch, all 57 update instructions and the back edge for one visit. -/
theorem control_le (pc n : ℕ) (hp : 2 ≤ P) (hh : h ≤ H) (side : P.size ≤ B) :
    let x := Cycle.add (Cycle.testCap (pc+82) n) (Cycle.leave (pc+82) h P)
    let X := controlFactor H B (addressBits pc) n
    x.time ≤ X ∧ x.ticks ≤ X := by
  have head := head_bits pc
  have finish := finish_bits pc n
  have s : addressBits P ≤ B := side
  have width : WalkState.width h P + 12 ≤ H + 10*B + 17 := by
    have := VoteRate.side_bits hp
    unfold WalkState.width
    omega
  simp only [controlFactor, Cycle.add, Cycle.testCap, Cycle.leave, Cycle.backCap,
    WalkAdvance.budget, WalkAdvance.ticks]
  refine ⟨Nat.add_le_add (by omega) (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.pow_le_pow_left width 2) _)) (by omega)),
    by omega⟩

/-- The last dispatch and the common budget for abort and success. -/
theorem terminal_le (pc n : ℕ) (hb : base ≤ F) (hh : h ≤ H) (side : P.size ≤ B) :
    let y := Cycle.add (Cycle.testCap (pc+82) n)
      (WalkFinish.budget h base P (Cycle.finishPC (pc+82) n))
    let Y := terminalFactor H B (addressBits F) (addressBits pc) n
    y.time ≤ Y ∧ y.ticks ≤ Y := by
  have finish := finish_bits pc n
  have addr : base.size + 2*P.size + (Cycle.finishPC (pc+82) n).size ≤
      addressBits F + 2*B + (addressBits pc+n+10) :=
    Nat.add_le_add (Nat.add_le_add (Nat.size_le_size hb) (Nat.mul_le_mul_left _ side)) finish
  simp only [terminalFactor, WalkFinish.budget_eq, Cycle.add, Cycle.testCap]
  refine ⟨Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ (Nat.add_le_add
    (by omega) (Nat.pow_le_pow_left (by omega) 2))), by omega⟩

#print axioms Cycle.code
#print axioms Cycle.cap
#print axioms initFactor
#print axioms controlFactor
#print axioms terminalFactor
#print axioms regroup
#print axioms log_le
#print axioms cap_eq
#print axioms head_bits
#print axioms vote_bits
#print axioms finish_bits
#print axioms init_le
#print axioms control_le
#print axioms terminal_le

end CVPRelease.CyclePrice
