import ExactCVP.ReleaseNetTape
import ExactCVP.ReleaseTapeRAM
import ExactCVP.ReleaseDraw
import ExactCVP.ReleasePickTicket
import ExactCVP.ReleaseNetFrontWriter
import ExactCVP.ReleaseNetFrontExamples

/-!
# A physical movement draw up to the residue stage

Put n, H and the tagged tape base in 210, 211 and 212. The caller need
only keep the occupied tape addresses outside the twenty cells in `writes`.
The front end computes the bin width in 213 and returns the two big-endian
bin values in 214 and 215. Registers 220–224 hold the active bit, modulus,
signed multiplier, residue base and reserved length. The two scalar outputs
are zero on padding. The residue descriptor is valid on both paths.

* `front_runs` accepts a caller window. `draw_runs` uses a concrete window
  and takes the physical tags and three registers as separate hypotheses.
* `execution` gives the exact return and prefix guarantees at any PC.
  `Execution.charge` and `Execution.polynomial` concern the same path.
* `Result.unpacked` gives the equations in terms of all five blocks.
  `Result.prepare` and `prepare_runs` identify the pure continuation with
  `NetTape.prepare`. The residue calculation belongs to this specification.
* `writer_client` composes with the earlier physical writer without copying.
  `zero_height`, `zero_j`, `invalid_bins` and `zero_rank` cover boundary cases.

Build the files with suffixes Text, Layout, Power, Bins, Header, Active,
Runs, Client, Placed, Trace, Space, Cost, Boundary, Tests, Examples, Writer,
then this file.
-/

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

variable {w : Window} {p n H : ℕ} {x : Tape n H}
  {P : RAMProgram} {s z y : RAMState}
variable {m : LinftySVP.Algorithm.Memory} {d : ℕ}

/-- The standalone ABI, including unchanged input cells and the exact
unconditional layout. Only selected prefixes contribute to active results. -/
theorem draw_runs (rank : m 210 = (n : ℤ)) (height : m 211 = (H : ℤ))
    (base : m 212 = (p : ℤ)) (tags : Pilot.B.Tagged m p (List.ofFn x))
    (away : ∀ j < NetTape.length n H, p+j ∉ writes) :
    Runs (window p n H) frontText m (55*H+324) writes (fun z =>
      Result p x z ∧ Pilot.B.Tagged z p (List.ofFn x) ∧
      z 213 = (binBits H : ℤ) ∧ z 214 = (u x : ℤ) ∧ z 215 = (v x : ℤ) ∧
      (z 220 = 1 ↔ u x ≤ H ∧ v x ≤ H) ∧
      (z 220 = 0 ↔ H < u x ∨ H < v x) ∧
      (z 220 = 0 → z 221 = 0 ∧ z 222 = 0) ∧
      (z 220 = 1 → z 221 = (modulus x : ℤ) ∧ z 222 = multiplier x) ∧
      z 223 = ((p+2*binBits H+(H+16) : ℕ) : ℤ) ∧ z 224 = ((n*(H+17) : ℕ) : ℤ) ∧
      TapeRAM.Resident z (z 223).toNat (residueBlock x)) := by
  have e : Entry m p x := ⟨rank, height, base, Draw.tagged_ofFn_iff.mp tags⟩
  apply (runs away e).result
  intro z _ r
  refine ⟨r, Draw.tagged_ofFn_iff.mpr r.tape, r.size, r.left, r.right, r.active_iff,
    r.padding_iff, fun h => ?_, fun h => ?_, ?_, ?_, r.block.2.2.1⟩
  · have bad := r.bad (r.padding_iff.mp h)
    exact ⟨bad.modulus, bad.multiplier⟩
  · have good := r.good (r.active_iff.mp h)
    exact ⟨good.modulus, good.multiplier⟩
  · rw [r.residue]
    unfold resPtr modPtr
    omega
  · rw [r.reserved, Residue.budget, one_mul]

/-- A subsequent fragment can branch on the flag, use the physical
residue descriptor and take its own frame and step budget. -/
theorem front_then {next : Text} {k : ℕ} {E : Finset ℕ} {post : LinftySVP.Algorithm.Memory → Prop}
    (A : Spec.Basis d n) (b : Bounds w p n H) (e : Entry m p x)
    (cont : ∀ z, SameOutside writes m z → Result p x z →
      continuation A H z = NetTape.prepare A H x → Runs w next z k E post) :
    Runs w (.seq frontText next) m (budget H + k) (writes ∪ E) post :=
  (front_runs b e).seq fun z fr r => cont z fr r (r.prepare A)

/-- Execution inside an arbitrary caller program. The frame, value,
actual price sum, prefix resources and resumption agree on a single return.
No bound on old scratch values, elapsed time or peak is required. -/
theorem execution (A : Spec.Basis d n) (e : Entry s.mem p x)
    (away : ∀ j < NetTape.length n H, p+j ∉ writes)
    (live : s.halted = false) (code : At P s.pc (ramFragment ctl (lowered frontText) s.pc)) :
    ∃ z, Execution (window p n H) P s z p x ∧
      ramRun P (ticks x) s = PMF.pure z ∧ z.pc = s.pc + 136 ∧ z.halted = false ∧
      Result p x z.mem ∧ continuation A H z.mem = NetTape.prepare A H x ∧
      (z.mem 220 = 0 ↔ NetTape.prepare A H x = .padding) ∧
      SameOutside writes s.mem z.mem ∧ PrefixIn frontText s.mem (ticks x) writes ∧
      WritePrefix P s (ticks x) writes ∧ Ticket.Executed P writes s (ticks x) (reads p x) ∧
      (∀ i : Fin (Residue.budget n H 1), ∀ t,
        ¬Ticket.Loaded P s (ticks x) (resPtr p H + i.val) t) ∧
      LinkedBounds.PrefixBounds P s (ticks x) (window p n H).hi (dataWidth (window p n H)) ∧
      (∃ q ops, Trace P s z (ticks x) (window p n H).hi (dataWidth (window p n H)) q ops ∧
        z.time = s.time + ∑ j ∈ Finset.range (ticks x), ramCost (q j).mem (ops j)) ∧
      ticks x ≤ 55*H + 324 ∧ z.time ≤ s.time + timePoly n H p.size s.pc.size ∧
      z.peak ≤ max s.peak (ramSpace s.mem + spacePoly n H p.size) ∧
      (∀ j ≤ ticks x, ∀ y ∈ (ramRun P j s).support,
        Entry y.mem p x ∧ SameOutside writes s.mem y.mem ∧
        y.time ≤ s.time + timePoly n H p.size s.pc.size ∧
        ramSpace y.mem ≤ ramSpace s.mem + spacePoly n H p.size ∧
        y.peak ≤ max s.peak (ramSpace s.mem + spacePoly n H p.size)) ∧
      ∀ extra, ramRun P (ticks x + extra) s = ramRun P extra z := by
  obtain ⟨z, g⟩ := front_placed (window_bounds away) e live code
  have ret := g.toPlaced.returned
  obtain ⟨_, _, time, _, peak⟩ := g.polynomial (y := z) le_rfl (by rw [ret]; simp)
  exact ⟨z, g, ret, g.pc, g.live, g.result, g.result.prepare A, g.result.padding_prepare A,
    g.toPlaced.frame, g.toPlaced.prefixIn, g.toPlaced.trace.writes, g.toPlaced.trace,
    g.no_residue_load, g.operands, g.charge.1, (ticks_le x).trans (budget_le H), time, peak,
    fun _ hj _ hy => g.polynomial hj hy, g.resume⟩

-- Programs, clocks, read logs and client computations.
#print axioms Setup.sizeText
#print axioms Setup.powText
#print axioms Draw.packText
#print axioms seed
#print axioms start
#print axioms countText
#print axioms nextBin
#print axioms binsText
#print axioms compareBins
#print axioms layout
#print axioms header
#print axioms exponent
#print axioms savePower
#print axioms translate
#print axioms candidateText
#print axioms toSign
#print axioms readSign
#print axioms publish
#print axioms activeText
#print axioms guardText
#print axioms frontText
#print axioms image
#print axioms u
#print axioms v
#print axioms modulus
#print axioms multiplier
#print axioms ticks
#print axioms reads
#print axioms budget
#print axioms timePoly
#print axioms spacePoly
#print axioms readReserved
#print axioms continuation
#print axioms NetTape.prepare

-- Physical and semantic certificates.
#print axioms clean
#print axioms text_size
#print axioms mem_writes
#print axioms writes_card
#print axioms power_path
#print axioms candidate_path
#print axioms header_path
#print axioms active_path
#print axioms front_path
#print axioms front_runs
#print axioms draw_runs
#print axioms front_prefix
#print axioms front_placed
#print axioms front_then
#print axioms execution
#print axioms Result.unpacked
#print axioms Result.ranges
#print axioms Result.prepare
#print axioms Result.ask_iff
#print axioms prepare_runs
#print axioms writer_client
#print axioms reads_addresses
#print axioms Execution.no_tape_write
#print axioms Execution.no_residue_load
#print axioms Execution.charge
#print axioms Execution.polynomial
#print axioms zero_height
#print axioms zero_j
#print axioms invalid_bins
#print axioms zero_rank
#print axioms Boundary.asymmetric
#print axioms Boundary.low_tape
#print axioms Boundary.height_zero_negative
#print axioms Boundary.first_padding
#print axioms Boundary.second_padding

end CVPRelease.NetFront
