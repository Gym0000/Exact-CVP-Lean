import ExactCVP.ReleaseNetFrontTests

/-! # Physical executions of the zero-height and two padding cases -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm renaming Program → RAMProgram, State → RAMState, Instr → RAMInstr,
  run → ramRun, step → ramStep, space → ramSpace, bits → ramBits, addressBits → addrBits,
  instructionCost → ramCost, deterministicState → nextState
open LinftySVP.Algorithm.Structured renaming fragment → ramFragment
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.NetFront
open NetTape (Bits Tape binBits unpack)

namespace Boundary

/-- Use the unmodified image at zero for a concrete run. Arbitrary old
values of every output, scratch and control register survive until entry. -/
theorem example_execution {n H : ℕ} (old : LinftySVP.Algorithm.Memory) (x : Tape n H) :
    ∃ s z, Entry s.mem 258 x ∧ (∀ a ∈ writes, s.mem a = old a) ∧
      Execution (window 258 n H) image s z 258 x ∧
      ramRun image (ticks x) s = PMF.pure z ∧ z.pc = 136 ∧ z.halted = false ∧
      z.time ≤ timePoly n H 9 0 ∧
      z.peak ≤ ramSpace s.mem + spacePoly n H 9 := by
  have away := high_away (n := n) (H := H) (p := 258) (by decide)
  obtain ⟨m, e, dirty⟩ := fixture old x 258 away (by intro j _; rw [mem_rg]; omega)
  let s : RAMState := ⟨0, m, false, 0, ramSpace m⟩
  obtain ⟨z, g⟩ := front_placed (s := s) (P := image) (window_bounds away) e rfl (At.self image)
  have ret := g.toPlaced.returned
  obtain ⟨_, _, time, _, peak⟩ := g.polynomial (y := z) le_rfl (by rw [ret]; simp)
  refine ⟨s, z, e, dirty, g, ret, g.pc, g.live, ?_, ?_⟩
  · change 0 + timePoly n H 9 0 ≥ z.time at time
    rwa [Nat.zero_add] at time
  · change z.peak ≤ max (ramSpace m) (ramSpace m + spacePoly n H 9) at peak
    rwa [max_eq_right (Nat.le_add_right ..)] at peak

theorem height_zero_negative (old : LinftySVP.Algorithm.Memory) :
    ∃ s z, Entry s.mem 258 allOnes ∧ (∀ a ∈ writes, s.mem a = old a) ∧
      ramRun image 324 s = PMF.pure z ∧ z.pc = 136 ∧ z.halted = false ∧
      z.mem 213 = 0 ∧ z.mem 220 = 1 ∧ z.mem 221 = 131071 ∧ z.mem 222 = -1 ∧
      z.mem 223 = 274 ∧ z.mem 224 = 0 ∧
      Ticket.Executed image writes s 324 (PickTicket.tagReads 258 (List.replicate 17 true)) := by
  obtain ⟨s, z, e, dirty, g, ret, pc, live, _⟩ := example_execution old allOnes
  obtain ⟨hu, hv, hP, ha, cost⟩ := ones_values
  have out := g.result.good (by omega)
  have trace := g.toPlaced.trace
  rw [cost] at ret trace
  refine ⟨s, z, e, dirty, ret, pc, live, g.result.size, out.active, ?_,
    out.multiplier.trans ha, g.result.residue, g.result.reserved, ?_⟩
  · rw [out.modulus, hP]; rfl
  · rw [show reads 258 allOnes = PickTicket.tagReads 258 (List.replicate 17 true) by decide] at trace
    exact trace

/-- A first bin of three at height two rejects, but still reads the second bin. -/
theorem first_padding (old : LinftySVP.Algorithm.Memory) :
    ∃ s z, Entry s.mem 258 leftBad ∧ (∀ a ∈ writes, s.mem a = old a) ∧
      ramRun image 93 s = PMF.pure z ∧ z.pc = 136 ∧ z.halted = false ∧
      z.mem 214 = 3 ∧ z.mem 215 = 0 ∧ z.mem 220 = 0 ∧ z.mem 221 = 0 ∧ z.mem 222 = 0 ∧
      Ticket.Executed image writes s 93 [(258,2),(259,2),(260,1),(261,1)] := by
  obtain ⟨s, z, e, dirty, g, ret, pc, live, _⟩ := example_execution old leftBad
  obtain ⟨hu, hv, cost, _⟩ := bad_values
  have out := g.result.bad (by omega)
  have trace := g.padding_reads out.active
  rw [cost] at ret trace
  refine ⟨s, z, e, dirty, ret, pc, live, ?_, ?_, out.active, out.modulus, out.multiplier, ?_⟩
  · rw [g.result.left, hu]; rfl
  · rw [g.result.right, hv]; rfl
  · rw [show binReads 258 leftBad = [(258,2),(259,2),(260,1),(261,1)] by decide] at trace
    exact trace

/-- The second bad bin takes the other branch and costs one extra jump. -/
theorem second_padding (old : LinftySVP.Algorithm.Memory) :
    ∃ s z, Entry s.mem 258 rightBad ∧ (∀ a ∈ writes, s.mem a = old a) ∧
      ramRun image 94 s = PMF.pure z ∧ z.pc = 136 ∧ z.halted = false ∧
      z.mem 214 = 0 ∧ z.mem 215 = 3 ∧ z.mem 220 = 0 ∧ z.mem 221 = 0 ∧ z.mem 222 = 0 ∧
      Ticket.Executed image writes s 94 [(258,1),(259,1),(260,2),(261,2)] := by
  obtain ⟨s, z, e, dirty, g, ret, pc, live, _⟩ := example_execution old rightBad
  obtain ⟨_, _, _, hu, hv, cost⟩ := bad_values
  have out := g.result.bad (by omega)
  have trace := g.padding_reads out.active
  rw [cost] at ret trace
  refine ⟨s, z, e, dirty, ret, pc, live, ?_, ?_, out.active, out.modulus, out.multiplier, ?_⟩
  · rw [g.result.left, hu]; rfl
  · rw [g.result.right, hv]; rfl
  · rw [show binReads 258 rightBad = [(258,1),(259,1),(260,2),(261,2)] by decide] at trace
    exact trace

end Boundary

#print axioms Boundary.example_execution
#print axioms Boundary.height_zero_negative
#print axioms Boundary.first_padding
#print axioms Boundary.second_padding
end CVPRelease.NetFront
