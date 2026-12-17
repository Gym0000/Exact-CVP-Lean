import ExactCVP.ReleaseRecoverRows
import ExactCVP.ReleaseSetupCounters
import ExactCVP.ReleaseGroupBuild
import ExactCVP.ReleaseRectSetupGroup
import ExactCVP.ReleaseRectSetupLimits

/-!
# Paid entry to the next nonempty rectangle

`text` is one fixed deterministic 38-instruction setup. The entry
registers 120 through 133 hold, in order,

* rank, coefficient base, midpoint ID base, difference ID base,
  other coefficient base, shift base, and frontier F,
* three true row counts, ambient dimension and the three scored bases.

Only these ports and the arrays in `Raw` need data. `Physical` is the
equivalent interface using signed memory lookups for the ordered pairs.
The count q of original coefficient rows is a specification parameter.
No width, block side, selected triple or clock is passed on the machine.

The setup computes n / 10, sets the accumulator to one, and doubles it
once per unit of the quotient. It writes
the counts, dimension, side, three zero indices, three scored bases and
F+n at 100 through 111. Seven indirect stores put the first seven
entry words at 258 through 264. The answer occupies [F,F+n) with
padding starting immediately afterwards. Both remain clean on return.
The complete setup write set is 20–22, 100–111, 256 and 258–264.
Every prefix preserves all raw ports, cell 257 and everything above 264.

`contract` exposes the same exact path as a Runs proof and as a placed
machine return. The charge is at most (33+6n) times
1+3A+(n+A+3)², for the input and placement width A in `addrWidth_eq`.
`handoff` splits a placement of `program` at the decoder-ready state.

`program` appends the entire search and recovery. The search reuses low
registers, including raw ports, and can advance the frontier in 111.
`Complete.result` protects 257 and [265,F) and identifies the next clean
tail. The original tagged wire, if still needed, must already have been
saved away from low scratch and 258–264. `initial_layout` gives the
actual loader's first unused address on the main rank branch.

`execute_pairs` uses the real independent representatives. `launch_pairs`
takes the decision guarantee and `closed_pairs` includes the final halt.
`from_group` is an optional layout for reusing a GroupBuild.Selected
result. Neither setup nor search performs the preceding deduplications.
-/
namespace CVPRelease.RectSetup

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun)
open CVP.Parameters renaming block → exponent

open CVP.Parameters (Schedule Fits)
open CVPRelease.Flow
open RecoverRows (Answer)
open LinftySVP.Algorithm (peak_le_initial_plus_twice_elapsed)

variable {p : Bank} {n a b c d q : ℕ} {m u : Memory} {W : Window}
variable {C : Twice.Cleared d n} {D : RecoverRows.Arrays n a b q}
  {R : Twice.Tables n a b c} {h : Spec.Coeff n} {H Z : Program} {s t : State}
variable {T : ℕ → ℕ} {plan : Schedule} {K : ℕ} {ρ δ : ℝ} {ν : PMF (Exit (Answer a b c n))}

/-- One witness for the deterministic run, paid time and peak, the
concrete Start, and the frame at every tick and every placement. -/
theorem contract (r : Raw p C D R h s.mem) (live : s.halted = false) (well : WellFormed s)
    (here : Guest.Placed H s.pc (code s.pc)) :
    let k := ticks n
    let A := addrWidth p n a b c d s.pc
    ∃ t, Return H p C D R h s t ∧ run H k s = PMF.pure t ∧
      t.pc = s.pc+38 ∧ t.halted = false ∧ WellFormed t ∧
      Runs (window p n a b c d) text s.mem k writes
        (fun u => u = t.mem ∧ Published p n a b c d u ∧ Raw p C D R h u) ∧
      PrefixIn text s.mem k writes ∧ SameOutside writes s.mem t.mem ∧
      RecoverRows.Start (p.search n) (rowWidth C R h) (sizeBound p n a b c d)
        C p.decoder (coeffWidth D R h) D R h t ∧
      t.mem 264 = (p.free : ℤ) ∧ t.mem 111 = ((p.free+n : ℕ) : ℤ) ∧
      Guest.Clean p.free t.mem ∧ k = 33+6*(n/10) ∧
      t.time ≤ s.time + (1+3*A+(n+A+3)^2)*(33+6*n) ∧
      t.peak ≤ s.peak + 2*(t.time-s.time) ∧
      ∀ j ≤ k, ∀ u ∈ (run H j s).support, Raw p C D R h u.mem ∧
        SameOutside writes s.mem u.mem ∧ ∀ i ≥ 265, u.mem i = s.mem i := by
  obtain ⟨t, ret⟩ := placed r live well here
  have reached : t ∈ (run H (ticks n) s).support := by
    rw [ret.run_eq, PMF.mem_support_pure_iff]
  exact ⟨t, ret, ret.run_eq, ret.physical.pc, ret.physical.live, ret.ready.search.well,
    ret.runs, ret.path.writes, ret.path.frame, ret.ready, ret.published.header.dst,
    ret.published.inputs.pad, (r.keep ret.path.frame).clean, tick_count n, ret.time,
    peak_le_initial_plus_twice_elapsed H _ s t well reached, ret.inputs⟩

/-- A single specification clock works at all ranks, placements and
inputs for this solver. No clock is needed to construct the image. -/
theorem uniform (fit : Fits plan ρ δ) (solver : Spec.Triangle Z δ) :
    ∃ (T : ℕ → ℕ) (K : ℕ), Signed.Calls Z T ∧ 0 < K ∧
      (∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ)) ∧
      ∀ {d n a b c q : ℕ} {p : Bank} {C : Twice.Cleared d n}
        {D : RecoverRows.Arrays n a b q} {R : Twice.Tables n a b c}
        {h : Spec.Coeff n} {s : State} {H : Program},
        Raw p C D R h s.mem → s.halted = false → WellFormed s →
        Guest.Placed H s.pc (program s.pc Z) →
        ∃ ν, Complete H Z T plan K p C D R h s ν ∧
          Segment H s (totalTicks plan K p n a b c d (rowWidth C R h) s.pc Z.length) ν ∧
          ∀ y ∈ ν.support, Result Z p C D R h s y ∧
            y.state.time ≤ s.time + limit plan K Z s.pc p C D R h ∧
            y.state.peak ≤ s.peak + 2*(y.state.time-s.time) := by
  obtain ⟨τ, k, hk, rate, calls⟩ := Signed.calls_of_triangle Z solver
  refine ⟨τ, k, calls, hk, rate, ?_⟩
  intro d n a b c q p C D R h s H raw live well here
  obtain ⟨μ, e⟩ := execute fit calls rate raw live well here
  refine ⟨μ, e, e.physical, ?_⟩
  intro y hy
  exact ⟨e.result y hy, (e.paid y hy).1.trans
    (Nat.add_le_add_left (Nat.le_of_succ_le e.charge.2) _), (e.paid y hy).2⟩

#print axioms divOps
#print axioms Setup.powText
#print axioms sideText
#print axioms scheduleText
#print axioms headerText
#print axioms text
#print axioms code
#print axioms program
#print axioms closedProgram
#print axioms ticks
#print axioms window
#print axioms budget
#print axioms clean
#print axioms size
#print axioms program_length
#print axioms tick_count
#print axioms exact_run
#print axioms runs
#print axioms placed
#print axioms contract
#print axioms from_memory
#print axioms from_group
#print axioms handoff
#print axioms execute
#print axioms execute_pairs
#print axioms uniform
#print axioms Complete.charge
#print axioms Complete.result
#print axioms Complete.observed
#print axioms Complete.coefficients
#print axioms Complete.words
#print axioms launch_pairs
#print axioms closed_pairs
#print axioms initial_layout
#print axioms Boundary.signed_placed
#print axioms Boundary.edges
#print axioms Boundary.huge
#print axioms Boundary.wide_side

end CVPRelease.RectSetup
