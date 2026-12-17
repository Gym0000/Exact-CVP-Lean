import ExactCVP.ReleaseTreeLaw
import ExactCVP.ReleaseLeafBatch
import ExactCVP.ReleaseRouteBatch
import ExactCVP.ReleaseFlagStage
import ExactCVP.ReleaseTreeEdgeResident
import ExactCVP.ReleaseTreeEdgeTests

/-!
# From a nonempty child table to the live capped root

The fragment occupies 1608 instructions at any program counter. The
producer returns at 565, the 11 adds return at 576, and the routing
writer and peel begin at 597 and 664. No instruction depends on the
job, quota, matrix or labels.

* `low_frame` protects registers 111 through 199 on the given producer
  executions. `producer_route` certifies every write up to each exit.
* `join` accepts any producer batch certified in this host. `Follow`
  identifies the full conditional law and the physical suffix.
* `release` includes the joint observable law, the projected stage,
  both clocks and the branch-specific memory and trace contracts.
  `Branch.calls` supplies the library runs and their prefix certificates.
* `stage` needs only the caller inputs and placement. The two widths
  in the job are proof parameters. The source table is nonempty by
  construction of the request. The number of marks can be zero.
* `prefixIn` applies in every image for the common prefix. For longer
  durations use `until_return` or the stopped trace in `Accounting`.
* `packed_input` witnesses the entry conditions over arbitrary dirty
  workspace. The extra layout is optional.

Build the ReleaseTreeEdge sources in suffix order Frame, Code, Adapter,
Online, Cost, Joint, Trace, Return, Read, Layout, Physical, Universal,
Prefix, Resident, Boundary, Tests, then this file.
-/

namespace CVPRelease.TreeEdge

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPRelease.Flow (Segment Exit)
open LeafBatch (Job Row Route)
open FlagImage (Stage)
open CVP.IntegerAveraging (Vec)

variable {d r D c : ℕ} {J : Job d r D c} {P : Program} {s z : State}

variable {a : Args}

/-- A single returned PMF gives both the complete observations and the
projected list consumed by the caller. All bounds concern the very same
stopping times. -/
theorem release (b : J.Valid) (g : Layout J a) (input : Input J a s.mem)
    (pc : s.pc = J.pc) (live : s.halted = false) (code : At P s.pc (image s.pc)) :
    PrefixIn program s.mem (common J a) (writes J (ceiling J a)) ∧
    ticks J a + price J a a.B ≤ (J.k+a.B+1)*rate J a ∧
    ∃ ν, Execution J a P s ν ∧
      Segment P s (ticks J a) ν ∧
      Stage P s (budget J a) (jointLaw J a)
        (fun w z => Ret J a s w.output z ∧ read J a z.mem = w) ν ∧
      Stage P s (budget J a) (law J a) (Ret J a s) (ν.map project) ∧
      ν.map (fun y => read J a y.state.mem) = jointLaw J a ∧
      ν.map (fun y => PeelRAM.readback (15*d+r) y.state.mem) = law J a ∧
      (∀ N ≥ ticks J a, run P N s = ν.bind fun y => run P (N-y.ticks) y.state) ∧
      ∀ y ∈ ν.support,
        Branch J a P s y ∧ Accounting J a P s y ∧ Ret J a s y.value.output y.state ∧
        y.state ∈ (run P y.ticks s).support ∧
        common J a ≤ y.ticks ∧ y.ticks ≤ ticks J a ∧
        y.state.pc = s.pc+1608 ∧ y.state.halted = false ∧
        y.value.marks.length = J.k ∧ y.value.paths.length = J.k ∧
        y.value.output = SplitPaths.collect J.q.M a.j a.B y.value.marks y.value.paths ∧
        PeelRAM.readback (15*d+r) y.state.mem = y.value.output ∧
        y.state.mem 212 = (y.value.output.length : ℤ) ∧
        AppendRegs a y.state.mem ∧ LeafBatch.Sources J y.state.mem ∧
        (∀ i, Unused (15*d+r) y.state.mem i → y.state.mem i = s.mem i) ∧
        y.state.time ≤ s.time + price J a y.value.output.length := by
  obtain ⟨ν,e⟩ := placed b g input pc live code
  refine ⟨prefixIn b g input,linear J a,ν,e,e.segment,e.joint_stage b.layout g input.raw pc,
    e.stage b.layout g input.raw pc,e.read_law b.layout,e.readback_law b.layout,e.segment.resume,?_⟩
  intro y hy
  have p := e.branch hy
  have ret := p.ret b.layout g input.raw pc
  have cost := p.account b.layout
  obtain ⟨n,l,out⟩ := p.shape b.layout
  exact ⟨p,cost,ret,e.segment.physical _ hy,p.minimum b.layout,e.segment.bounded _ hy,
    ret.pc,ret.live,n,l,out,ret.value,ret.count,ret.append,p.sources b.layout,
    fun _ off => p.unused b.layout off,cost.time⟩

/-- A caller-facing stage with the independent route experiment after
the iid marks. Its result law is also obtained by reading just the
returned machine memory. -/
theorem stage (b : J.Valid) (g : Layout J a) (input : Input J a s.mem)
    (pc : s.pc = J.pc) (live : s.halted = false) (code : At P s.pc (image s.pc)) :
    let target := (GDD.Prob.iidList
      ((CVP.Poisson.uniform (Front.Bits J.q.reader.count)).map (J.q.reader.read J.q.M)) J.k).bind
        fun xs => (SplitPaths.routeWords a.j J.k).map (SplitPaths.collect J.q.M a.j a.B xs)
    ∃ μ, Stage P s ((J.k+a.B+1)*rate J a) target (Ret J a s) μ ∧
      μ.map (fun y => PeelRAM.readback (15*d+r) y.state.mem) = target := by
  intro target
  obtain ⟨ν,e⟩ := placed b g input pc live code
  refine ⟨ν.map project,e.stage b.layout g input.raw pc,?_⟩
  rw [PMF.map_comp]
  exact e.readback_law b.layout

#print axioms ops
#print axioms adapter
#print axioms program
#print axioms image
#print axioms ticks
#print axioms price
#print axioms budget
#print axioms common
#print axioms image_length
#print axioms sites
#print axioms low_frame
#print axioms producer_route
#print axioms Link.runs
#print axioms link
#print axioms join
#print axioms Branch.calls
#print axioms Execution.realize
#print axioms Execution.independent
#print axioms Execution.joint_stage
#print axioms linear
#print axioms until_return
#print axioms prefixIn
#print axioms packed_input
#print axioms release
#print axioms stage
#print axioms zero_quota
#print axioms Tests.zero_count
#print axioms Tests.zero_stride
#print axioms Tests.signed_run
#print axioms Tests.cross_run

end CVPRelease.TreeEdge
