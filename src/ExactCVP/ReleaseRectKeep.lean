import ExactCVP.ReleaseRectSetup
import ExactCVP.ReleaseSpill
import ExactCVP.ReleaseFlagStage
import ExactCVP.ReleaseRectKeepLinked
import ExactCVP.ReleaseRectKeepTests

/-!
# Keeping a chronological caller across the complete rectangle and ZWT search

Use `contract` with a solver clock and `uniform` with the decision
guarantee alone. The only machine inputs are those of `RectSetup.Raw`.
If the coefficient table and ID maps are given by physical lookups,
`from_memory` derives them. The two counts of representatives may differ.

## Layout and control

* At entry, 120–133 are the usual raw ports. Let F be the word in 126.
  The 200-instruction entry stores registers 134–199 in [F,F+66) in
  increasing order and adds 66 to register 126.
* The middle image is exactly `RectSetup.program (pc+200) Z`. The
  original arrays remain in place. The shifted decoder uses [F+66,F+66+n)
  for the signed candidate. The search may grow its arena on every turn.
* The 207-instruction return reads address 264 indirectly into 214,
  subtracts 66 into 126 and exports the guest flag and triple to 210–213
  before reloading all 66 words. Word 111 still holds the returned clean
  frontier. Word 126 once again names the occupied spill area.
* `Result` frames 257 and [265,F), including the old best row.
  `Result.candidate` uses 214 and 111 alone. `execute_group` also carries
  the chronological group descriptors and the stable occurrence IDs.
  The middle image has full use of its low scratch registers.

## Law and charges

`Complete.traced` gives the map from every supported guest exit to its
own physical reload. `Complete.accesses` identifies the effective addresses
and values in the host. `Tagged.stage` and `Tagged.observed` retain the
distinction between a reported origin and an all-failure fallback.

`Complete.clock` gives the exact charged time per branch. `bill` adds
7608 + 269 * F.size + 132 * width to the existing shifted setup and search
limit. The width is the maximum bit length of the incoming bank.
No code or port depends on a cost, observed maximum, or stopping time.

`linked` gives the residual run equation in an arbitrary continuation.
`closed` observes the joint result on a halted machine. The unconditional
boundary run uses the actual setup and decoder around a destructive test
block. The signed and zero-stride search tests use the complete image and
the same solver hypotheses as `execute`.
-/
namespace CVPRelease.RectKeep

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RectSetup (Bank Raw Space Ports Payload rowWidth coeffWidth)
open RecoverRows (Answer)
open CVPRelease.Flow
open CVP.Parameters (Schedule Fits)
open CVP.Parameters renaming block → exponent

variable {p : Bank} {n a b c d q : ℕ} {m u : Memory} {W : Window}
  {C : Twice.Cleared d n} {D : RecoverRows.Arrays n a b q}
  {R : Twice.Tables n a b c} {h : Spec.Coeff n} {H Z : Program} {s t : State}
variable {T : ℕ → ℕ} {plan : Schedule} {K : ℕ} {ρ δ : ℝ}
  {μ ν : PMF (Exit (Answer a b c n))} {x y : Exit (Answer a b c n)}

/-- One witness carries the program, the unconditioned joint law, the
charged segment and the representation needed by a scoring continuation. -/
theorem contract (fit : Fits plan ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (raw : Raw p C D R h s.mem) (live : s.halted = false) (well : WellFormed s)
    (site : Guest.Placed H s.pc (program s.pc Z)) :
    let limit := bill plan K Z s.pc p C D R h (width s.mem)
    ∃ ν, Tagged H Z T plan K p C D R h s ν ∧
      FlagImage.Stage H s limit (law Z T C R h) (Result Z p C D R h s) ν ∧
      ∀ y ∈ ν.support,
        y.state ∈ (run H y.ticks s).support ∧ y.ticks + 1 ≤ limit ∧
        y.state.time + 1 ≤ s.time + limit ∧ y.state.peak ≤ s.peak + 2*(y.state.time-s.time) ∧
        y.state.pc = s.pc + (program s.pc Z).length ∧ y.state.halted = false ∧
        WellFormed y.state ∧ (∀ j, 134 ≤ j → j < 200 → y.state.mem j = s.mem j) ∧
        y.state.mem 135 = s.mem 135 ∧ y.state.mem 257 = s.mem 257 ∧
        (∀ j, 265 ≤ j → j < p.free → y.state.mem j = s.mem j) ∧
        y.state.mem 214 = ((p.free+66 : ℕ) : ℤ) ∧ y.state.mem 264 = y.state.mem 214 ∧
        Candidate n (coeffWidth D R h + 2) y.value.2 y.state.mem ∧
        observe n y.state.mem = (Rectangle.indices y.value.1, R.decode h y.value.1) := by
  obtain ⟨ν, e⟩ := execute_tagged fit calls rate raw live well site
  have run := e.toComplete
  refine ⟨ν, e, run.stage, ?_⟩
  intro y hy
  have out := run.result y hy
  obtain ⟨ticks, time, peak⟩ := run.paid well y hy
  exact ⟨run.physical.physical y hy, ticks, time, peak, out.pc, out.live, out.well,
    out.bank, out.bank 135 (by decide) (by decide), out.gap, out.old, out.answer,
    out.header.dst.trans out.answer.symm, out.candidate, by rw [out.observed, out.value]⟩

theorem from_memory (fit : Fits plan ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (input : RectSetup.Physical p q C R h s.mem) (live : s.halted = false)
    (well : WellFormed s) (site : Guest.Placed H s.pc (program s.pc Z)) :
    ∃ ν, Tagged H Z T plan K p C input.data R h s ν ∧
      FlagImage.Stage H s (bill plan K Z s.pc p C input.data R h (width s.mem))
        (law Z T C R h) (Result Z p C input.data R h s) ν := by
  obtain ⟨ν, e⟩ := execute_tagged fit calls rate input.raw live well site
  exact ⟨ν, e, e.toComplete.stage⟩

/-- Choose one clock and rate constant for all raw states, ranks, host
programs and placements, directly from the triangle decision hypothesis. -/
theorem uniform (fit : Fits plan ρ δ) (solver : Spec.Triangle Z δ) :
    ∃ (T : ℕ → ℕ) (K : ℕ), Signed.Calls Z T ∧ 0 < K ∧
      (∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ)) ∧
      ∀ {d n a b c q : ℕ} {p : Bank} {C : Twice.Cleared d n}
        {D : RecoverRows.Arrays n a b q} {R : Twice.Tables n a b c}
        {h : Spec.Coeff n} {s : State} {H : Program},
        Raw p C D R h s.mem → s.halted = false → WellFormed s →
        Guest.Placed H s.pc (program s.pc Z) →
        ∃ ν, Tagged H Z T plan K p C D R h s ν ∧
          FlagImage.Stage H s (bill plan K Z s.pc p C D R h (width s.mem))
            (law Z T C R h) (Result Z p C D R h s) ν := by
  obtain ⟨τ, k, pos, rate, calls⟩ := Signed.calls_of_triangle Z solver
  refine ⟨τ, k, calls, pos, rate, ?_⟩
  intro d n a b c q p C D R h s H raw live well here
  obtain ⟨ν, e⟩ := execute_tagged fit calls rate raw live well here
  exact ⟨ν, e, e.toComplete.stage⟩

-- Machine code, including the fixed text used on both sides of the guest.
#print axioms ptr
#print axioms slot
#print axioms regs
#print axioms advance
#print axioms recover
#print axioms report
#print axioms enterOps
#print axioms leaveOps
#print axioms enterText
#print axioms leaveText
#print axioms image
#print axioms enterCode
#print axioms leaveCode
#print axioms program
#print axioms closedProgram
#print axioms Boundary.embed
#print axioms Boundary.clobber
#print axioms Boundary.test

-- Library paths, the complete physical call, and the downstream laws.
#print axioms fixed
#print axioms clean
#print axioms program_length
#print axioms width_iff
#print axioms unit_eq
#print axioms BlockRun.time
#print axioms BlockRun.prefix_frame
#print axioms shifted_raw
#print axioms Entry.runs
#print axioms Restore.runs
#print axioms handoff
#print axioms restore
#print axioms execute
#print axioms execute_tagged
#print axioms contract
#print axioms from_memory
#print axioms uniform
#print axioms Complete.route
#print axioms Complete.accesses
#print axioms Complete.coupling
#print axioms Complete.clock
#print axioms Complete.charge
#print axioms Complete.stage
#print axioms Complete.stage_of_width
#print axioms Complete.result
#print axioms Complete.failed
#print axioms Complete.observed
#print axioms Complete.words
#print axioms Complete.success
#print axioms Tagged.stage
#print axioms Tagged.observed
#print axioms Tagged.failures
#print axioms Result.candidate
#print axioms Result.caller
#print axioms Result.held_row
#print axioms Result.chronology
#print axioms execute_group
#print axioms execute_pairs
#print axioms linked
#print axioms closed
#print axioms Boundary.roundtrip
#print axioms Boundary.wide_negative
#print axioms Boundary.origin_tags
#print axioms Boundary.signed_search
#print axioms Boundary.zero_stride

end CVPRelease.RectKeep

