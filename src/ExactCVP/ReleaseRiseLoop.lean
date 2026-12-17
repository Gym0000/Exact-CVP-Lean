import ExactCVP.ReleaseSpineRise
import ExactCVP.ReleaseSpineLaw
import ExactCVP.ReleaseForestRun
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseFlagStage
import ExactCVP.ReleaseRiseLoopInterface
import ExactCVP.ReleaseRiseLoopTwo

/-!
# Charged reconstruction over a resident descending spine

`program body pc` has length 77 + body.length. The single body is linked
at pc+76. All internal jumps in it use labels relative to the start of
body. Its return address holds the jump through register 164.

`Start` supplies the original interpretation, descent output, metadata
and clean frontier. `Single` is the only implementation premise. The
slot sees a supported child on the actual physical invocation. It may
borrow the protected cells provided it restores them on return.

`release` exposes a typed stage and the law of reading the returned RAM.
Use `Complete.stage` for the erased law on the actual backward readback,
`Traversal.visit` for any slot, `Scan.library` for the reader's library
contract and `Complete.resume` to continue in the same host. The final
original descriptor is available via `Output.ports` and the child table
via `Output.table`. No original forest runs here.

`from_output` spells out the raw assumptions. `single_iff` expresses the
one-frame obligation using just the live cursor, row words and registers.
`joined` also charges the physical descent. The one-record and zero-cut
fixtures use a cache adjacent to the six-word records and arbitrary
initial scratch words.

Build the ReleaseRiseLoop files in suffix order Code, Data, Bank, Visit,
Paid, Turn, Loop, Law, Trace, Boundary, Descent, Physical, Interface,
Fixture, Tests, Two, then this entry.
-/
namespace CVPRelease.RiseLoop

open LinftySVP.Algorithm (Program State run)
open LinftySVP.Algorithm.Structured (At SameOutside)
open SpineLaw (Table rank erase)
open FlagImage (Stage)
open RecPlan (fair)
open CVPRelease.Flow (Exit)

variable {m n unit : ℕ} {x : Input m n} {P body : Program} {entry : State}

/-- The one-slot reconstruction theorem. The typed law, exact visit path,
instruction count, clock and continuation all refer to one exit PMF. -/
theorem release (h : Start x entry) (site : At P entry.pc (program body entry.pc))
    (single : Single x P body entry unit) :
    let B := cost x body unit entry.pc
    let l := rank x.A x.variance
    let p := RecPlan.build fair n (6 + Regime.logarithm n) x.A x.t x.variance
    ∃ μ : PMF (Exit Table), Complete x P body entry unit μ ∧
      Stage P entry B p
        (fun ys z => Output x body entry unit (erase ys) z ∧ readRows l z.mem = ys)
        (μ.map fun e => Exit.mk (SpineLaw.read l e.value) e.state e.ticks) ∧
      μ.map (fun e => readRows l e.state.mem) = p ∧
      μ.map (fun e => child e.state.mem) = p.map erase ∧
      (∀ e ∈ μ.support, Output x body entry unit e.value e.state ∧
        SameOutside (changes x.firstFree (free e.state.mem)) entry.mem e.state.mem ∧
        Traversal x P body entry unit e.value e.state e.ticks ∧
        e.state ∈ (run P e.ticks entry).support ∧ e.ticks ≤ B ∧
        entry.time + e.ticks ≤ e.state.time ∧ e.state.time ≤ entry.time + B) ∧
      B ≤ budget x body unit entry.pc ∧
      ∀ N ≥ B, run P N entry = μ.bind (fun e => run P (N-e.ticks) e.state) := by
  intro B l p
  obtain ⟨μ,c⟩ := complete h site single
  refine ⟨μ,c,c.typed,c.readback,c.physical_law,?_,cost_le ..,c.resume⟩
  intro e he
  obtain ⟨path,lo,hi,bd,_,tr⟩ := c.charged e he
  exact ⟨c.output e he,(c.output e he).frame h,tr,path,bd,lo,hi⟩

#print axioms bootOps
#print axioms boot
#print axioms relocate
#print axioms installed
#print axioms dispatch
#print axioms program
#print axioms joinedProgram
#print axioms host
#print axioms readRows
#print axioms child
#print axioms program_length
#print axioms sites
#print axioms boot_run
#print axioms Booted.library
#print axioms Finish.library
#print axioms Start.schedule
#print axioms Scan.library
#print axioms Request.typed
#print axioms Request.actual
#print axioms single_iff
#print axioms turn
#print axioms Turn.outgoing
#print axioms headers
#print axioms execute
#print axioms Output.ports
#print axioms Output.table
#print axioms Output.frame
#print axioms Traversal.visit
#print axioms Traversal.fuel
#print axioms Complete.stage
#print axioms Complete.typed
#print axioms Complete.charged
#print axioms Complete.readback
#print axioms Complete.physical_law
#print axioms Complete.visits
#print axioms from_output
#print axioms joined
#print axioms release
#print axioms no_aux
#print axioms zero_first
#print axioms linked
#print axioms skip_halt
#print axioms first_call
#print axioms both_calls
#print axioms zero_cut

end CVPRelease.RiseLoop
