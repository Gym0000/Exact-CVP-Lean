import ExactCVP.ReleaseStep
import ExactCVP.ReleaseAddress
import ExactCVP.ReleaseAluText

/-!
# One-step simulation of the five arithmetic instructions

The same proof applies to all five operations. The guest run and the
sixteen-instruction host run are exact deterministic laws of the given RAM.
The host returns at the next block boundary, including at the end of G.
-/

namespace CVPRelease.Alu

open LinftySVP.Algorithm CVPRelease.Guest CVPRelease.Simulation

variable {H G : Program} {base F : ℕ} {z : Mark} {s : State} {d a b : ℕ}

/-- One complete arithmetic block of the fixed compiler, with the original
simulation price and one new journal occurrence. -/
theorem arithmetic_step (op : Kind)
    (pl : Placed H base (Compile.program base G)) (h : Inv G base F z s)
    (live : z.guest.halted = false) (fetch : G[z.guest.pc]? = some (op.instr d a b)) :
    Realizes H G base F z s 1 := by
  have placed : Placed H s.pc (Compile.block base G z.guest.pc (op.instr d a b)) := by
    rw [h.pc_live live fetch]
    exact Compile.here pl fetch
  obtain ⟨t, exec, ⟨_, written⟩, outside, _⟩ := op.host_run placed h.live h.high h.regs h.image
  refine one_deterministic (xs := z.journal ++ [d]) (op.guest_run live fetch) exec.path le_rfl ?_
  refine ⟨⟨h.high, exec.live, ?_, written.regs, written.image⟩, caller_frame outside, ?_, ?_⟩
  · change t.pc = location base G (z.guest.pc + 1)
    exact exec.pc.trans (h.location_next live fetch).symm
  · simp
  · change t.time + logBits F (z.journal ++ [d]) + 64 * z.guest.time ≤
      s.time + logBits F z.journal +
        64 * (z.guest.time + instructionCost z.guest.mem (op.instr d a b)) +
        1 * price F base G.length (z.journal.length + 1)
    rw [exec.time, Nat.one_mul]
    have bound := op.blockCost_price base G.length F z.journal z.guest.mem d a b
    omega

/-- Simulate signed addition, allowing the destination to alias either source. -/
theorem add_step
    (pl : Placed H base (Compile.program base G)) (h : Inv G base F z s)
    (live : z.guest.halted = false) (fetch : G[z.guest.pc]? = some (.add d a b)) :
    Realizes H G base F z s 1 :=
  arithmetic_step .add pl h live fetch

/-- Simulate signed subtraction in the original operand order. -/
theorem sub_step
    (pl : Placed H base (Compile.program base G)) (h : Inv G base F z s)
    (live : z.guest.halted = false) (fetch : G[z.guest.pc]? = some (.sub d a b)) :
    Realizes H G base F z s 1 :=
  arithmetic_step .sub pl h live fetch

/-- Simulate multiplication with the guest's product of operand-width charges. -/
theorem mul_step
    (pl : Placed H base (Compile.program base G)) (h : Inv G base F z s)
    (live : z.guest.halted = false) (fetch : G[z.guest.pc]? = some (.mul d a b)) :
    Realizes H G base F z s 1 :=
  arithmetic_step .mul pl h live fetch

/-- Simulate integer Euclidean division, including the zero quotient for divisor zero. -/
theorem ediv_step
    (pl : Placed H base (Compile.program base G)) (h : Inv G base F z s)
    (live : z.guest.halted = false) (fetch : G[z.guest.pc]? = some (.ediv d a b)) :
    Realizes H G base F z s 1 :=
  arithmetic_step .ediv pl h live fetch

/-- Simulate integer Euclidean remainder, retaining the dividend for divisor zero. -/
theorem emod_step
    (pl : Placed H base (Compile.program base G)) (h : Inv G base F z s)
    (live : z.guest.halted = false) (fetch : G[z.guest.pc]? = some (.emod d a b)) :
    Realizes H G base F z s 1 :=
  arithmetic_step .emod pl h live fetch

end CVPRelease.Alu
