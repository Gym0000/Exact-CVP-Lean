import ExactCVP.ReleaseEndLeaf
import ExactCVP.ReleaseTraverse
import ExactCVP.ReleaseLeafBatchInterface
import ExactCVP.ReleaseLeafBatchSources

/-! # A batch of independent fresh leaves in one resident RAM

`text` is a 565-instruction producer. Its entry requires one EndLeaf
fresh input and the count in register 100. The ten-instruction prologue
saves descriptors in 101 through 110. At offset 10 the machine tests
101, and at offset 13 it enters the only occurrence of `freshText`.
Eleven direct instructions repair the descriptors, add the rank to 219
and decrement 101 before the back edge. The tape and vector are reused
without any clearing obligation. The child table must be nonempty.

`fullText` adds the eleven-instruction readback loop at offset 565.
Its only arguments are the count in 100, the original base in 102 and
the rank in 248. Each signed word passes through 114 in increasing
address order. The caller resumes live at offset 576.

* `Job.Input.dirty` permits arbitrary previous workspace contents.
* `producer` is the standalone returning segment. `release` includes
  the downstream scan. `from_input` derives the widths for packed data.
* `Coupled` retains the tape labels. `Visit.preserved` gives the physical
  countdown, tape and suffix protecting any chosen record. `Complete.loads`
  locates the scan accesses relative to the original program entry.
* `Accounting` gives a stopped path with every fetched instruction,
  effective write target, exact charge, peak and live high sources.
  `Job.radius_eq` and `Job.polynomial` expose the time and tick bounds.
* Build the ReleaseLeafBatch files in suffix order, ending with this
  file. Code, Frame, Registers, Control, Round, Walk, Read, Scan, Loads,
  Full, Cost, Route, Paths, Meters, Draws, Coupling, Zero, Two, Interface,
  Index, Sources. -/

namespace CVPRelease.LeafBatch

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open PickRow (Bases)
open EndLeaf (Request FreshLayout FreshInput FreshExecution freshWrites freshText)
open CVPRelease.Flow (Segment Exit)

variable {d r D c : ℕ}
variable {J : Job d r D c} {m u v : Memory} {i j : ℕ} {s z : State} {P : Program}

open EndLeaf (Sample)

/-- Producer-only entry. It returns at offset 565 with the three-register
readback header, the original high data, and the next destination. -/
theorem producer (b : J.Valid) (h : J.Input s.mem) (pc : s.pc = J.pc)
    (live : s.halted = false) (code : At P s.pc (image s.pc)) :
    ∃ μ : PMF (Exit (List (Row (15*d+r)))), Batch J P s μ ∧
      Segment P s J.ticks μ ∧
      μ.map (fun x => read (15*d+r) x.state.mem) =
        (List.replicate J.k ()).mapM
          (fun _ => (TapeRAM.tapeLaw J.q.reader.count).map (J.q.reader.read J.q.M)) ∧
      ∀ x ∈ μ.support, Result J s x ∧ x.state ∈ (run P x.ticks s).support ∧
        x.state.mem 219 = (J.stop : ℤ) ∧ Header J.dst J.k (15*d+r) x.state.mem ∧
        WordsAt x.state.mem J.dst (x.value.flatMap vw) ∧
        x.ticks ≤ (J.k+1) * (tickFactor * J.R^5) ∧
        x.state.time ≤ s.time + (J.k+1) * (timeFactor * J.R^21) ∧
        ∃ states ops, Trace P J.pc (J.pc+565) (area J 0 J.k) s x.state x.ticks states ops ∧
          x.state.time = s.time + ∑ i ∈ Finset.range x.ticks, instructionCost (states i).mem (ops i) := by
  obtain ⟨μ,e⟩ := walk b h pc live code
  refine ⟨μ,e,e.segment,(e.law b.layout).1,?_⟩
  intro x hx
  have a := e.path x hx
  have r := a.result b.layout
  obtain ⟨states,ops,tr⟩ := a.route.trace
  obtain ⟨t,f,steps,price⟩ := J.polynomial
  exact ⟨r,e.segment.physical _ hx,r.ready.input.destPtr,r.ready.header,r.data.words_zero,
    (e.segment.bounded _ hx).trans (t.trans steps),
    r.clock.trans (Nat.add_le_add_left (f.trans price) _),states,ops,tr,(tr.fees r.clock).1⟩

/-- Public contract of the whole placed fragment. The two probability
laws refer to one and the same stopping state and tick count. The tape
sequence is erased by projecting only the label. The memory marginal
is also obtained by decoding the returned state without either label. -/
theorem release (b : J.Valid) (h : J.Input s.mem) (pc : s.pc = J.pc)
    (live : s.halted = false) (code : At P s.pc (fullImage s.pc)) :
    let n := 15*d+r
    let target := (List.replicate J.k ()).mapM
      (fun _ => (TapeRAM.tapeLaw J.q.reader.count).map (J.q.reader.read J.q.M))
    At P J.site (fragment ctl (lowered freshText) J.site) ∧
    ∃ τ : PMF (Exit (List (Sample J.q))),
      let μ := τ.map (project J.q)
      Coupled J P s τ ∧
      τ.map Exit.value = (List.replicate J.k ()).mapM
        (fun _ => TapeRAM.tapeLaw J.q.reader.count) ∧
      (∀ x ∈ τ.support, ∀ l : Fin x.value.length, Visit J P s x l) ∧
      Execution J P s μ ∧ Segment P s J.fullTicks μ ∧
      μ.map Exit.value = target ∧
      μ.map (fun y => read n y.state.mem) = target ∧
      μ.map (fun y => flat y.state.mem) = target.map (List.flatMap vw) ∧
      J.fullTicks ≤ (J.k+1) * (tickFactor * J.R^5) ∧
      J.fullTime ≤ (J.k+1) * (timeFactor * J.R^21) ∧
      (∀ N ≥ J.fullTicks, run P N s = μ.bind fun y => run P (N-y.ticks) y.state) ∧
      ∀ y ∈ μ.support,
        Complete J P s y ∧ Accounting J P s y ∧
        y.state.pc = s.pc+576 ∧ y.state.halted = false ∧
        y.value.length = J.k ∧ WordsAt y.state.mem J.dst (y.value.flatMap vw) ∧
        Header J.dst J.k n y.state.mem ∧ y.state.mem 219 = ((J.dst+J.k*n : ℕ) : ℤ) ∧
        FreshInput J.q J.a J.p (J.dst+J.k*n) y.state.mem ∧
        SameOutside (area J 0 J.k) s.mem y.state.mem ∧
        ∃ x, History J P s x ∧ Result J s x ∧ x.value = y.value ∧
          x.state ∈ (run P x.ticks s).support ∧
          y.ticks = x.ticks + scanTicks (J.k*n) ∧
          Scan J P (y.value.flatMap vw) x.state y.state ∧
          (∀ l : Fin (y.value.flatMap vw).length, ∀ v ∈ (run P (4+l.val*6) x.state).support,
            Chunks.indirect v.mem P[v.pc]? =
              some (.read (J.dst+l.val) ((y.value.flatMap vw).get l))) := by
  intro n target
  have first : At P s.pc (image s.pc) := code.first
  have atSite := placement first
  rw [pc] at atSite
  obtain ⟨τ,a⟩ := coupled b h pc live code
  have e := a.output b.layout
  obtain ⟨rows,words⟩ := e.law
  obtain ⟨_,_,ticks,time⟩ := J.polynomial
  refine ⟨atSite,τ,a,a.independent,fun _ hx l => a.visit hx l,e,e.segment,
    e.distribution,rows,words,ticks,time,e.segment.resume,?_⟩
  intro y hy
  have done := e.ends _ hy
  obtain ⟨x,hist,res,mem,scan,elapsed,val⟩ := done.path
  exact ⟨done,e.accounting b.layout h hy,by rw [pc]; exact done.pc,done.live,done.length,
    done.data.words_zero,done.ready.header,done.cursor.1,done.ready.input,done.frame,
    x,hist,res,val.symm,mem,elapsed,scan,scan.loads⟩

-- Executable text, placement and cost formulas.
#print axioms saveOps
#print axioms nextOps
#print axioms beginOps
#print axioms fetchOps
#print axioms EndLeaf.freshText
#print axioms body
#print axioms loopText
#print axioms text
#print axioms scanText
#print axioms fullText
#print axioms image
#print axioms fullImage
#print axioms Job.W
#print axioms Job.R
#print axioms Job.rate
#print axioms Job.ticks
#print axioms Job.time
#print axioms Job.fullTicks
#print axioms Job.fullTime
#print axioms tickFactor
#print axioms timeFactor

-- Verified interfaces, visits, write frames, clocks and boundary cases.
#print axioms placement
#print axioms packed_layout
#print axioms packed_input
#print axioms Job.Input.dirty
#print axioms adapters
#print axioms save_exact
#print axioms next_exact
#print axioms paid_runs
#print axioms iteration
#print axioms walk
#print axioms scan_runs
#print axioms execute
#print axioms coupled
#print axioms Coupled.realize
#print axioms Coupled.visit
#print axioms Drawn.resident
#print axioms Visit.preserved
#print axioms Sources.frame
#print axioms Complete.loads
#print axioms Complete.route
#print axioms Execution.accounting
#print axioms Job.radius_eq
#print axioms Job.polynomial
#print axioms producer
#print axioms release
#print axioms from_input
#print axioms Boundary.zero_count
#print axioms Boundary.rank_zero
#print axioms Boundary.signed_pair

end CVPRelease.LeafBatch
