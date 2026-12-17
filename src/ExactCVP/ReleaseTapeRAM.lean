import ExactCVP.Draw
import ExactCVP.ReleaseDraw
import ExactCVP.ReleaseFlow
import ExactCVP.ReleaseWalk
import ExactCVP.ReleaseTapeRAMZero

/-!
# Fixed randomized tape and integer subroutines

* `full_tape` and `integer_return` are the library entry points. Put the
  destination base in 200 and its length in 201. Both words are read-only.
  Registers 206 and 208 receive the base and exclusive end. The only other
  writes outside the output interval are to 20–23 and control cell 256,
  plus 24 for the reader. Neither the base nor the length is a code parameter.
* `tape_independent` and `number_independent` compose with an arbitrary
  earlier `Flow.Segment`. The next base and PC can depend on its realized exit.
  `bank_segment` gives a concrete two-sample program with adjacent outputs.
* `multiplier_segment` takes the base, N and h in 200, 202 and 203. The RAM
  computes `Walk.multiplierBits` in 201. `signed_initial_draw` is the law at
  the interface to the remaining walk.
* `tapeProgram` and `numberProgram` are fixed closed programs. They use the
  length of an arbitrary input buffer and write starting at 258. Their laws
  are `tape_execute` and `number_execute`, with all-path resource contracts
  `tape_every` and `number_every`. The complete state laws in `tape_closed`
  and `number_closed` include the last charged halt.

In `Call`, the ticks are the number of physical transitions. The separate
`time` field bounds actual log-cost charges. The prefix bound uses the larger
of the caller's initial sparse memory size and recorded peak.
-/

namespace CVPRelease.TapeRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {P : LinftySVP.Algorithm.Program} {s : LinftySVP.Algorithm.State} {p L : ℕ}

/-- A resident uniform tape at an arbitrary physical PC. Every possible
tape labels a live return with the actual tagged contents and descriptors. -/
theorem full_tape (high : 257 < p) (args : Args s.mem p L) (live : s.halted = false)
    (placed : At P s.pc (image tapeText s.pc)) :
    let out := tapeOut (L := L) s
    TapeRun (Draw.tightWindow p L high) P s p L ∧
    Flow.Segment P s (tapeTicks L) (exits (tapeLaw L) out (tapeTicks L)) ∧
    PrefixSafe P s (tapeTicks L) (tapeCost L (addrWidth p L P.length)) (tapeWrites p L) ∧
    (run P (tapeTicks L) s).map (Draw.observe p L) = tapeLaw L ∧
    (∀ t, (out t).pc = s.pc + 15 ∧ (out t).halted = false ∧ Prepared (out t).mem p L ∧
      Resident (out t).mem p t ∧ SameOutside (tapeWrites p L) s.mem (out t).mem) ∧
    ∀ extra, run P (tapeTicks L + extra) s = (tapeLaw L).bind fun t => run P extra (out t) := by
  have path := tape_run (w := Draw.tightWindow p L high) high le_rfl args live placed
  refine ⟨path, path.call.segment, ?_, path.marginal, fun t =>
    ⟨path.call.pc t, path.call.live t, path.args t, path.resident t, path.call.frame (tapeLaw_mem t)⟩,
    path.call.resume⟩
  have resources := path.call.prefix_resources
  rw [unit_tight, tape_ticks] at resources
  rw [tape_ticks]
  exact resources

/-- The integer subroutine returns a physical nonnegative word in register
20 and leaves the source tape resident. The ticket observation is total
and its range proof follows from the stronger raw-register equality. -/
theorem integer_return (high : 257 < p) (args : Args s.mem p L) (live : s.halted = false)
    (placed : At P s.pc (image numberText s.pc)) :
    ∃ ret, NumberRun (Draw.tightWindow p L high) P s p L ret ∧
      Flow.Segment P s (numberTicks L)
        (exits (Walk.uniform (Nat.two_pow_pos L)) ret (numberTicks L)) ∧
      PrefixSafe P s (numberTicks L) (numberCost L (addrWidth p L P.length)) (numberWrites p L) ∧
      (run P (numberTicks L) s).map (readTicket L) = Walk.uniform (Nat.two_pow_pos L) ∧
      (∀ a, (ret a).pc = s.pc + 30 ∧ (ret a).halted = false ∧
        (ret a).mem 20 = (a.val : ℤ) ∧ bits ((ret a).mem 20) ≤ L ∧
        SameOutside (numberWrites p L) s.mem (ret a).mem) ∧
      (∀ t : Tape L, Resident (ret (Draw.ticket t)).mem p t) ∧
      ∀ extra, run P (numberTicks L + extra) s =
        (Walk.uniform (Nat.two_pow_pos L)).bind fun a => run P extra (ret a) := by
  obtain ⟨ret, path⟩ := number_run (w := Draw.tightWindow p L high)
    high le_rfl le_rfl args live placed
  refine ⟨ret, path, path.segment, ?_, path.marginal, fun a =>
    ⟨path.call.pc a, path.call.live a, (path.result a).1, (path.result a).2,
      path.call.frame (numberLaw_mem a)⟩, path.resident, path.call.resume⟩
  have resources := path.call.prefix_resources
  rw [unit_tight, number_ticks] at resources
  rw [number_ticks]
  exact resources

end CVPRelease.TapeRAM
