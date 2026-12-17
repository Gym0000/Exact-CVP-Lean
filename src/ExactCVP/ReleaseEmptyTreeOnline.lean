import ExactCVP.ReleaseEmptyTreeDraw

/-! # The common random prefix and its tape-dependent deterministic continuation -/

namespace CVPRelease.EmptyTree
open LinftySVP.Algorithm (Memory Program State run run_add bits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP CVP.BinaryFiber CVP.IntegerAveraging
open FlagImage (Stage Local)
open CVPRelease.Flow (Exit Segment)
open Guest (Clean)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

namespace Args
variable (a : Args)

abbrev stride := Front.recordBits 0 (Front.groupBits a.j) a.j
abbrev tapeLen := a.stride*a.u
def pathBase := a.stop+a.tapeLen
def peelBase := a.pathBase+a.u+a.u

theorem stride_eq : a.stride = (a.j+1)*(2*(a.j+1)+1) := by
  rw [stride,Front.recordBits_eq,Nat.zero_add,Front.groupBits]

/-- Joint sample space in program order. Both uniforms include the singleton cases. -/
noncomputable def law : PMF a.Label :=
  (Poisson.uniform a.Matrix).bind fun M => (Poisson.uniform a.Tape).map (Prod.mk M)

theorem support (x : a.Label) : x ∈ a.law.support :=
  (PMF.mem_support_bind_iff ..).mpr ⟨x.1,MatrixDraw.law_mem _,
    (PMF.mem_support_map_iff ..).mpr ⟨x.2,TapeRAM.tapeLaw_mem _,rfl⟩⟩

/-- Only the scalar dimensions of the batch enter this clock. -/
def routeTicks :=
  (6 + (1 + (Front.groupBits a.j*(3+3)+3) + 6)) + TapeRAM.tapeTicks a.tapeLen +
    (5 + RouteTape.listTicks (Front.groupBits a.j) a.j a.u)
def fixed := a.prepTicks + a.routeTicks
def fixedWrites := prepWrites a ∪ (RouteBatch.setupRegs ∪
  TapeRAM.tapeWrites a.stop a.tapeLen ∪
  (RouteBatch.linkRegs ∪ RouteTape.listWrites a.pathBase (a.pathBase+a.u) a.u))

theorem route_ticks (M : a.Matrix) : RouteBatch.ticks (a.batch M) = a.routeTicks := rfl
theorem route_le : a.routeTicks ≤ (a.u+1)*RouteBatch.tickRate a.j :=
  RouteBatch.ticks_le (a.batch 0)

def peelTicks := (a.u+a.B+1)*PeelRAM.tickRate a.n a.j a.stride

open RouteKeysRAM.Table (bitCount)

def address (len : ℕ) := bitCount a.stop + bitCount a.u + bitCount len + a.stride + 3
def peelAddress (pc : ℕ) := PeelRAM.addressRate (bitCount a.n) (bitCount a.j)
  (bitCount a.u) (bitCount a.B) (bitCount a.peelBase) (bitCount pc)

def peelRate (pc : ℕ) := PeelRAM.timeRate a.n a.j 0 a.stride (bitCount a.u)
  (Front.groupBits a.j+1) (a.peelAddress (pc+135+88))

def treeTime (len pc : ℕ) := a.prepTime pc +
  ((a.u+1)*RouteBatch.timeRate a.j (a.address len) + (a.u+a.B+1)*a.peelRate pc)

theorem online_time (x : a.Label) (len pc : ℕ) :
    (a.batch x.1).onlineTime len (pc+135) =
    (a.u+1)*RouteBatch.timeRate a.j (a.address len) + (a.u+a.B+1)*a.peelRate pc := by
  have zero : (a.batch x.1).coeffBits = 0 := a.coeff x
  rw [RouteBatch.Batch.onlineTime,RouteBatch.Batch.peelRate,zero]
  rfl

end Args

/-- The state indexed by M enters the fixed 1032-word online site.
The later two states are indexed by the pair of physical draws. -/
structure Execution (P : Program) (s : State) (a : Args) (v : a.Matrix → State)
    (out final : a.Label → State) (delay : a.Label → ℕ) : Prop where
  start : Prepared P s a v
  online : ∀ M, RouteBatch.Online P (v M) (a.batch M)
    (fun t => out (M,t)) (fun t => final (M,t)) (fun t => delay (M,t))

variable {a : Args} {P : Program} {s : State} {v : a.Matrix → State}
  {out final : a.Label → State} {delay : a.Label → ℕ}

theorem execute (h : Input a s.mem) (live : s.halted = false)
    (site : At P s.pc (image tree s.pc)) :
    ∃ v out final delay, Execution P s a v out final delay := by
  obtain ⟨v,start⟩ := prepared h live site.first
  have online (M : a.Matrix) : At P (v M).pc (RouteBatch.onlineCode (v M).pc) := by
    rw [start.pc]
    exact site.second
  choose out final delay r using fun M => RouteBatch.online_placed (a.valid h.high M)
    (start.ready M).input (start.live M) (online M)
  exact ⟨v,fun x => out x.1 x.2,fun x => final x.1 x.2,fun x => delay x.1 x.2,start,r⟩

namespace Execution
variable (r : Execution P s a v out final delay)
include r

theorem placed_route (M : a.Matrix) :
    run P a.routeTicks (v M) = (Poisson.uniform a.Tape).map fun t => out (M,t) :=
  (r.online M).toPhysical.law

theorem run_eq : run P a.fixed s = a.law.map out := by
  rw [Args.fixed,run_add,r.start.run_eq,PMF.bind_map,Args.law,PMF.map_bind]
  apply congrArg (Poisson.uniform a.Matrix).bind
  funext M
  rw [PMF.map_comp]
  exact r.placed_route M

theorem written : WritePrefix P s a.fixed a.fixedWrites :=
  Pilot.B.drawWritePrefix_map r.start.run_eq
    (writePrefix_mono r.start.written Finset.subset_union_left)
    (fun M => writePrefix_mono (r.online M).call.writes Finset.subset_union_right)

theorem reached (x : a.Label) : out x ∈ (run P a.fixed s).support := by
  rw [r.run_eq]
  exact (PMF.mem_support_map_iff ..).mpr ⟨x,a.support x,rfl⟩

theorem handoff (x : a.Label) : RouteBatch.Handoff (a.batch x.1) x.2 (out x).mem :=
  (r.online x.1).handoff x.2

theorem peel (x : a.Label) :
    PeelRAM.Physical P (a.source x) a.B (out x) (final x) (delay x) :=
  ((r.online x.1).peel x.2).path

theorem frame (x : a.Label) : SameOutside (treeWrites a x) s.mem (final x).mem :=
  (r.start.frame x.1).union_trans ((r.online x.1).frame x.2)

theorem pc (x : a.Label) : (final x).pc = s.pc+1167 := by
  have eq : (final x).pc = (v x.1).pc+1032 := (r.online x.1).exit_pc x.2
  rw [eq,r.start.pc]

theorem live (x : a.Label) : (final x).halted = false := (r.peel x).returned.live

theorem ticks (x : a.Label) : delay x ≤ a.peelTicks :=
  ((r.online x.1).peel x.2).ticks

theorem time (x : a.Label) : (final x).time ≤ s.time+a.treeTime P.length s.pc := by
  have b : (final x).time ≤ (v x.1).time +
      (a.batch x.1).onlineTime P.length (v x.1).pc := (r.online x.1).time_le x.2
  rw [r.start.pc,a.online_time x] at b
  exact (b.trans (Nat.add_le_add_right (r.start.time x.1) _)).trans_eq (Nat.add_assoc ..)

/-- Both tape invocations and all deterministic calls have their own
library certificates on the same trace. -/
theorem deterministic (x : a.Label) :
    Runs (PeelRAM.window (a.source x) a.B) PeelRAM.program (out x).mem (delay x)
      (PeelRAM.writes (a.source x) a.B) (fun m => m = (final x).mem ∧
        PeelRAM.Output (a.source x) a.B m) ∧
    PrefixIn PeelRAM.program (out x).mem (delay x) (PeelRAM.writes (a.source x) a.B) ∧
    SameOutside (PeelRAM.writes (a.source x) a.B) (out x).mem (final x).mem :=
  ⟨(r.peel x).runs,(r.peel x).exactPath.writes,(r.peel x).exactPath.frame⟩

end Execution

theorem tree_prefix {m : Memory} (h : Input a m) :
    PrefixIn tree m a.fixed a.fixedWrites := by
  rintro H y rfl live site
  obtain ⟨_,_,_,_,r⟩ := execute h live site
  exact r.written

#print axioms Args.fixed
#print axioms Args.treeTime
#print axioms execute
#print axioms Execution.run_eq
#print axioms Execution.deterministic
#print axioms tree_prefix
end CVPRelease.EmptyTree
