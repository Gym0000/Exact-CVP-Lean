import ExactCVP.ReleaseStep
import ExactCVP.ReleaseAddress
import ExactCVP.ReleaseControlSpan

/-!
# One-step simulation for compiled control instructions

A taken jump resumes at the boundary of the clamped guest PC. A nonpositive
test runs through the rest of the block. Guest halt uses the constant one
in the ABI to transfer to the live caller continuation.
-/

namespace CVPRelease.Control
open LinftySVP.Algorithm Guest Simulation

variable {H G : Program} {base F : ℕ} {z : Simulation.Mark} {s : State}

/-- Simulate an arbitrary signed positive test in the placed compiler output.
The target may be the current guest PC or any natural number past the end. -/
theorem jmpPos_step {a j : ℕ}
    (pl : Guest.Placed H base (Compile.program base G))
    (h : Simulation.Inv G base F z s) (live : z.guest.halted = false)
    (fetch : G[z.guest.pc]? = some (.jmpPos a j)) :
    Simulation.Realizes H G base F z s 1 := by
  let v := z.guest.mem a
  let next := if 0 < v then j else z.guest.pc + 1
  have guest : run G 1 z.guest = PMF.pure
      (z.guest.advance (instructionCost z.guest.mem (.jmpPos a j)) next z.guest.mem false) := by
    rw [run_one, step_deterministic G z.guest _ live fetch (by simp) (by simp)]
    rfl
  obtain ⟨t, host, pt, lt, _, ct, fr, _⟩ := jmpPos_exec pl h live fetch
  have pc : t.pc = location base G next := by
    rw [pt]
    unfold next v
    split
    · rfl
    · exact (h.location_next live fetch).symm
  exact one_deterministic (xs := z.journal) guest host (jumpTicks_le v)
    (control_span h lt pc fr (jumpWrites_bank v) ct (jumpCost_le F base a j _ G z.guest.mem))

/-- Halt the guest, keeping the host live at the actual return address.
No instruction in the caller continuation is consumed by this step. -/
theorem halt_step
    (pl : Guest.Placed H base (Compile.program base G))
    (h : Simulation.Inv G base F z s) (live : z.guest.halted = false)
    (fetch : G[z.guest.pc]? = some .halt) :
    Simulation.Realizes H G base F z s 1 := by
  have guest : run G 1 z.guest = PMF.pure
      (z.guest.advance 1 z.guest.pc z.guest.mem true) := by
    rw [run_one, step_halt G z.guest live fetch]
  obtain ⟨t, host, pt, lt, _, ct, fr, _⟩ := halt_exec pl h live fetch
  exact one_deterministic (xs := z.journal) guest host (by decide)
    (control_span h lt pt fr (by simp) ct (haltCost_le F base G.length _))

end CVPRelease.Control
