import ExactCVP.ReleaseTurnStack
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseHotSetup
import ExactCVP.ReleaseFlagStage
import ExactCVP.ReleaseHotFramesLaw
import ExactCVP.ReleaseHotFramesPhysical
import ExactCVP.ReleaseHotFramesSites
import ExactCVP.ReleaseHotFramesSigned

/-!
# Two nested hot LIST calls inside a live outer call

The fixed program is `program L R pc`. Each supplied program is compiled
at its own absolute entry PC. There are four straight-line caller texts.

* 61 instructions copy 218 to 158 and push the parent and 17 words.
* After the left LIST, 61 instructions copy 248 to 225 and pop.
* 32 instructions copy 218 to 159 and 41 to 157 and push the parent and 7 words.
* After the right LIST, 31 instructions copy 248 to 225 and pop.

The two frame bases are F and the first returned frontier G. At the two
entries the signed contents of 257 are F and G, and 212 points to F+18
and G+8. The slots protect the high interval from 265 to the pushed cursor
and the current link only on return. A returned table lies between that
cursor and the new clean frontier. H bounds both returned allocations.
The first return leaves eight words for the second frame.

`placements` identifies all ten consecutive subprograms in the host.
`release` gives the actual two-call proof from the post-setup words.
`cached_stage` takes the supported postcondition of HotSetup.cached_stage.
`execute` allows a caller-chosen width bound. `hot_calls` specializes the
laws to the two requests read at the actual entries. `Execution.receipt`
exposes both guest runs, the four paid blocks and their actual PCs.
`Receipt.clock`, `Receipt.frames`, `Receipt.library` and `Receipt.prefixes`
are pathwise statements about these same states.
-/
namespace CVPRelease.HotFrames

open LinftySVP.Algorithm (Program State Memory run bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open TurnStack
open Spill (Reg Checked)
open Spec (Coeff)
open FlagImage (Stage)
open CVPRelease.Flow (Exit)
open scoped RSA.Machine.Primitives

open LinftySVP.Algorithm (space WellFormed)

variable {m n F H q B C : ℕ} {P : Program} {s : State} {L R : Slot}
    {tag : Coeff n} {p r : PMF (Rows n)}

/-- This proof bound never examines an old destination or a low scratch word. -/
noncomputable def wordBound (H : ℕ) (u : Memory) := max (savedWidth u) (addressBits H)

/-- The only guest assumptions are the two supported stages. The right
stage need be supplied only at actual entries reachable through the first
call and its own push. In particular its RAM exit law can depend on the
entire machine state, with a fixed marginal on the ordered rows. -/
theorem release (input : Input m F q tag s.mem) (pos : 0 < n) (room : F+18 ≤ H)
    (live : s.halted = false) (here : Guest.Placed P s.pc (program L R s.pc))
    (first : LeftSlot L P s m F H q (wordBound H s.mem) B tag p)
    (second : RightSlot L R P s m F H q (wordBound H s.mem) B C tag p r) :
    let w := wordBound H s.mem
    let T := B+C+cost H w 185
    ∃ ρ, Execution L R P s m F H q w B C tag p r ρ ∧
      Stage P s T (ordered p r) (Done L R s m F H q tag) ρ ∧
      ρ.map (fun e => read n e.state.mem) = ordered p r ∧
      (∀ N ≥ T, run P N s = ρ.bind fun e => run P (N-e.ticks) e.state) ∧
      ∀ e ∈ ρ.support, e.state.halted = false ∧ e.state.pc = exitPC L R s.pc ∧
        e.ticks ≤ B+C+185 ∧ e.state.time ≤ s.time+T ∧
        e.state.peak ≤ TapeRAM.baseline s + 2*T ∧
        space e.state.mem ≤ TapeRAM.baseline s + 2*T ∧
        SameOutside (changed F (free e.state.mem)) s.mem e.state.mem ∧
        (∃ G, Output m F G H q tag s.mem e.value.1 e.value.2 e.state.mem) ∧
        ∃ a z u b t i j, Receipt L R P s m F H q w B C tag e a z u b t i j := by
  obtain ⟨ρ, path⟩ := execute input pos room (input.fits (by omega) (saved_fits _))
    (le_max_right ..) live here first second
  refine ⟨ρ, path, ?_, path.read_law, path.resume, ?_⟩
  · rw [← total_eq]; exact path.stage
  intro e he
  have done := (path.stage.post e he).1
  obtain ⟨_, ticks, time, peak, sp⟩ := path.resources e he
  obtain ⟨_, out⟩ := done.result
  have le := Nat.mul_le_mul_left 2 (Nat.sub_le_iff_le_add'.mpr time)
  exact ⟨done.live, done.pc, ticks, time, peak.trans (Nat.add_le_add_left le _),
    sp.trans (Nat.add_le_add_left le _), out.frame input.entry.clean,
    done.result, path.receipt input he⟩

/-- At the cached setup boundary, the only height premise is the original
setup frontier being high. All pointer, dimension, shift, liveness and
space facts here follow from the supported setup state. -/
theorem cached_stage {x : State} {U o b : ℕ} {A : Spec.Basis m n} {y : Fin m → ℚ}
    {tape : TapeRAM.Tape n} (ready : HotSetup.Ready true x o U b A y tape s)
    (high : 265 ≤ U) (pos : 0 < n) (room : HotSetup.finish U m n + 18 ≤ H)
    (here : Guest.Placed P s.pc (program L R s.pc))
    (first : LeftSlot L P s m (HotSetup.finish U m n) H (HotSetup.shift U m n)
      (wordBound H s.mem) B (ActualTags.bitLift tape) p)
    (second : RightSlot L R P s m (HotSetup.finish U m n) H (HotSetup.shift U m n)
      (wordBound H s.mem) B C (ActualTags.bitLift tape) p r) :
    let F := HotSetup.finish U m n
    let q := HotSetup.shift U m n
    let w := wordBound H s.mem
    let T := B+C+cost H w 185
    ∃ ρ, Execution L R P s m F H q w B C (ActualTags.bitLift tape) p r ρ ∧
      Stage P s T (ordered p r) (Done L R s m F H q (ActualTags.bitLift tape)) ρ ∧
      ρ.map (fun e => read n e.state.mem) = ordered p r ∧
      ∀ e ∈ ρ.support, e.state.peak ≤ s.peak + 2*T ∧ space e.state.mem ≤ s.peak + 2*T ∧
        e.state.mem 257 = x.mem 257 ∧ e.state.mem 221 = x.mem 221 ∧
        e.state.mem 222 = x.mem 222 ∧
        WarmClear.readTag e.state.mem (e.state.mem 158).toNat n = tape ∧
        WordsAt e.state.mem (e.state.mem 158).toNat (List.ofFn (ActualTags.bitLift tape)) := by
  obtain ⟨ρ, path, stage, law, _, _⟩ :=
    release (cached_input ready high) pos room ready.live here first second
  refine ⟨ρ, path, stage, law, ?_⟩
  intro e he
  obtain ⟨pe, sp⟩ := path.space_bound ready.formed e he
  obtain ⟨_, out⟩ := (stage.post e he).1.result
  exact ⟨pe, sp, out.anchor.trans ready.kept.marker,
    out.stock.matrix.trans (ready.kept.score _ (by decide) (by decide)),
    out.stock.target.trans (ready.kept.score _ (by decide) (by decide)), out.stock.tag⟩

#print axioms left
#print axioms right
#print axioms cursorCopy
#print axioms Frame.enter
#print axioms Frame.leave
#print axioms Frame.put
#print axioms Frame.take
#print axioms Frame.startPC
#print axioms Frame.stopPC
#print axioms Frame.nextPC
#print axioms Frame.wrapper
#print axioms program
#print axioms rightPC
#print axioms exitPC
#print axioms installed_program
#print axioms pcs
#print axioms program_length
#print axioms placements
#print axioms Frame.enter_length
#print axioms Frame.leave_length
#print axioms Frame.advance
#print axioms Frame.sites
#print axioms left_legal
#print axioms right_legal
#print axioms cursor_valid
#print axioms limits
#print axioms lengths
#print axioms Frame.up
#print axioms outside
#print axioms Copied.high
#print axioms Start.low
#print axioms Back.old
#print axioms ArrayAt.le
#print axioms ArrayAt.address
#print axioms ArrayAt.stop
#print axioms widen
#print axioms Frame.Legal.ports_free
#print axioms Frame.above
#print axioms enter_runs
#print axioms leave_runs
#print axioms wrapper_stage
#print axioms left_start
#print axioms Input.stock
#print axioms Back.shift
#print axioms Back.bank
#print axioms common
#print axioms Back.leftRows
#print axioms right_start
#print axioms output
#print axioms pairs_support
#print axioms read_table
#print axioms Output.shift
#print axioms request_eq
#print axioms first_call
#print axioms second_call
#print axioms execute
#print axioms Execution.read_law
#print axioms Execution.resume
#print axioms Execution.receipt
#print axioms Execution.resources
#print axioms Receipt.clock
#print axioms Receipt.actual
#print axioms Receipt.prefixes
#print axioms Receipt.library
#print axioms Receipt.high
#print axioms Receipt.frames
#print axioms LeftStart.cached
#print axioms RightStart.cached
#print axioms hot_calls
#print axioms release
#print axioms cached_stage
#print axioms Boundary.exact_fit
#print axioms Boundary.initial_ok
#print axioms Boundary.probe_placed
#print axioms Boundary.signed

end CVPRelease.HotFrames
