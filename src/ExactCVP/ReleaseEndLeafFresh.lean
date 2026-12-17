import ExactCVP.ReleaseEndLeafFreshBudget

/-! # The fresh tape and leaf as a single physical segment -/

namespace CVPRelease.EndLeaf

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber CVPBase RationalChart
open PickRow (Prepared Bases)

open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open TapeRAM (tapeTicks tapeLaw tapeOut tapeWrites baseline)

variable {d r D k H Y p dst : ℕ} {q : Request d r D k} {a : Bases}
    {s : State} {P : Program}

abbrev Sample (q : Request d r D k) := Scalar.Tape q.reader.count

def freshWrites (q : Request d r D k) (a : Bases) (dst : ℕ) :=
  tapeWrites a.src q.reader.count ∪ writes a dst (15*d+r) k

/-- The realized elapsed clock and actual tick count of the deterministic
part of the physical call. These values may depend on the whole tape. -/
noncomputable def bill (q : Request d r D k) (s : State) (ret : Sample q → State)
    (rev : Sample q → ℕ) (t : Sample q) : Adaptive.Charge :=
  ⟨fuel (q.withTape t) (rev t), (ret t).time - (tapeOut s t).time⟩

noncomputable def joint (q : Request d r D k) (s : State) (ret : Sample q → State)
    (rev : Sample q → ℕ) :=
  AfterDraw.joint (tapeLaw q.reader.count) ret (tapeTicks q.reader.count) (bill q s ret rev)

/-- Every occurrence of t in the reader is the realization of this one draw.
The random writer has a fixed-length prefix. The deterministic suffix has
its own exact prefix for each sample, before the caller resumes. -/
structure FreshExecution (P : Program) (s : State) (q : Request d r D k) (a : Bases)
    (p dst H Y : ℕ) (ret : Sample q → State) (rev : Sample q → ℕ) : Prop where
  layout : FreshLayout q a p dst
  input : FreshInput q a p dst s.mem
  draw : TapeRAM.TapeRun (Draw.tightWindow a.src q.reader.count layout.reader.srcHigh)
    P s a.src q.reader.count
  written : PrefixIn TapeRAM.tapeText s.mem (tapeTicks q.reader.count) (tapeWrites a.src q.reader.count)
  bounds : PrefixBounds P s (tapeTicks q.reader.count) (a.src+q.reader.count)
    ((Draw.tightWindow a.src q.reader.count layout.reader.srcHigh).env (s.pc+15)).width
  safe : TapeRAM.PrefixSafe P s (tapeTicks q.reader.count) (drawCap q a p dst s.pc H).time
    (tapeWrites a.src q.reader.count)
  before : ∀ j < tapeTicks q.reader.count, ∀ u ∈ (run P j s).support,
    s.pc ≤ u.pc ∧ u.pc < s.pc+15
  leaf : ∀ t, ∃ y z u, Execution P (tapeOut s t) y z u (ret t) (q.withTape t) a p dst H Y (rev t)
  move : ∀ t, Adaptive.Move P (writes a dst (15*d+r) k)
    (cap q.base a p dst (s.pc+15) H Y) (tapeOut s t) (ret t) (bill q s ret rev t)
  segment : Flow.Segment P s (freshCap q a p dst s.pc H Y).ticks (joint q s ret rev)

/-- The uniform writer and the deterministic leaf execute in the same
program, with no reset of the memory, time, peak or absolute PC. -/
theorem fresh_placed (b : FreshLayout q a p dst) (hq : 0 < q.Q) (hn : 0 < q.nOrig)
    (hy : q.base.leaf.Small Y) (fields : PickRow.Chart q.base.leaf H)
    (h : FreshInput q a p dst s.mem) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered freshText) s.pc)) :
    ∃ ret rev, FreshExecution P s q a p dst H Y ret rev := by
  obtain ⟨draw,wr,bd,safe,inside⟩ := draw_local b hq fields h live code
  have each (t : Sample q) : ∃ v rev y z u,
      Execution P (tapeOut s t) y z u v (q.withTape t) a p dst H Y rev := by
    have here : At P (tapeOut s t).pc (fragment ctl (lowered text) (tapeOut s t).pc) := by
      rw [draw.call.pc t]
      exact code.second
    obtain ⟨y,z,u,v,rev,e⟩ := placed (b.sample t) hq hn hy fields (h.ready b draw t)
      (draw.call.live t) here
    exact ⟨v,rev,y,z,u,e⟩
  choose ret rev leaf using each
  have move (t : Sample q) : Adaptive.Move P (writes a dst (15*d+r) k)
      (cap q.base a p dst (s.pc+15) H Y) (tapeOut s t) (ret t) (bill q s ret rev t) := by
    obtain ⟨_,_,_,e⟩ := leaf t
    have action := e.move
    rw [draw.call.pc t] at action
    exact action
  have seg := AfterDraw.complete draw.call move
  have ticks := (draw_bound hq fields a p dst s.pc b.reader.srcHigh).1
  have limit := Nat.add_le_add_right ticks (cap q.base a p dst (s.pc+15) H Y).ticks
  exact ⟨ret,rev,b,h,draw,wr,bd,safe,inside,leaf,move,
    fun x hx => (seg.bounded x hx).trans limit,seg.physical,
    fun _ hn' => seg.resume _ (limit.trans hn')⟩

variable {ret : Sample q → State} {rev : Sample q → ℕ}

theorem FreshExecution.during_draw (e : FreshExecution P s q a p dst H Y ret rev)
    {j : ℕ} (hj : j ≤ tapeTicks q.reader.count) {v : State} (hv : v ∈ (run P j s).support) :
    FreshInput q a p dst v.mem :=
  e.input.frame e.layout (e.safe j hj v hv).2.1

/-- This prefix is indexed from the writer's actual exit on t. It is
also a supported prefix of the original run. In particular the frame
includes the writer, and every cumulative and matrix cell is still live. -/
theorem FreshExecution.during_leaf (e : FreshExecution P s q a p dst H Y ret rev)
    (t : Sample q) {j : ℕ} (hj : j ≤ fuel (q.withTape t) (rev t)) {v : State}
    (hv : v ∈ (run P j (tapeOut s t)).support) :
    let limit := freshCap q a p dst s.pc H Y
    v ∈ (run P (tapeTicks q.reader.count+j) s).support ∧ v.halted = false ∧
    Resident (q.withTape t) a p dst v.mem ∧ SameOutside (freshWrites q a dst) s.mem v.mem ∧
    v.time ≤ s.time + limit.time ∧ v.peak ≤ baseline s + 2*limit.time ∧
    space v.mem ≤ baseline s + 2*limit.time := by
  intro limit
  obtain ⟨_,_,_,leaf⟩ := e.leaf t
  have pick := e.draw.call.physical (TapeRAM.tapeLaw_mem t)
  have path : v ∈ (run P (tapeTicks q.reader.count+j) s).support := by
    rw [LinftySVP.Algorithm.run_add,PMF.mem_support_bind_iff]
    exact ⟨_,pick,hv⟩
  obtain ⟨_,left,first,_⟩ := e.safe _ le_rfl _ pick
  obtain ⟨on,right,time,_⟩ := prefix_safe leaf.paid j hj v hv
  rw [e.draw.call.pc t] at time
  have bound : v.time ≤ s.time + limit.time :=
    time.trans ((Nat.add_le_add_right first _).trans (Nat.add_assoc ..).le)
  have growth := TapeRAM.run_growth path
  have total : baseline v ≤ baseline s + 2*limit.time := by omega
  exact ⟨path,on,(leaf.preserved j hj v hv).1,left.union_trans right,bound,
    (le_max_left ..).trans total,(le_max_right ..).trans total⟩

theorem FreshExecution.returned (e : FreshExecution P s q a p dst H Y ret rev) (t : Sample q) :
    let limit := freshCap q a p dst s.pc H Y
    let j := tapeTicks q.reader.count + (bill q s ret rev t).ticks
    j ≤ limit.ticks ∧ ret t ∈ (run P j s).support ∧ (ret t).pc = s.pc+539 ∧
    (ret t).halted = false ∧ Output (q.withTape t) a p dst H Y (ret t).mem ∧
    SameOutside (freshWrites q a dst) s.mem (ret t).mem ∧
    (ret t).time ≤ s.time + limit.time ∧ (ret t).peak ≤ baseline s + 2*limit.time ∧
    space (ret t).mem ≤ baseline s + 2*limit.time := by
  intro limit j
  obtain ⟨_,_,_,leaf⟩ := e.leaf t
  have mem : ret t ∈ (run P (fuel (q.withTape t) (rev t)) (tapeOut s t)).support := by
    rw [leaf.paid.returned,PMF.mem_support_pure_iff]
  obtain ⟨path,on,_,fr,bounds⟩ := e.during_leaf t le_rfl mem
  have pc := leaf.pcs.2.2.2.1
  rw [e.draw.call.pc t] at pc
  have bound := e.segment.bounded ⟨t,ret t,j⟩
    ((PMF.mem_support_map_iff ..).mpr ⟨t,TapeRAM.tapeLaw_mem t,rfl⟩)
  exact ⟨bound,path,pc,on,leaf.result,fr,bounds⟩

/-- Read the returned memory without consulting the sample label. -/
def observe (n dst : ℕ) (v : State) : Fin n → ℤ := fun j => v.mem (dst+j.val)

theorem FreshExecution.law (e : FreshExecution P s q a p dst H Y ret rev) :
    (joint q s ret rev).map (fun x => observe (15*d+r) dst x.state) =
      (tapeLaw q.reader.count).map (q.reader.read q.M) := by
  rw [joint,AfterDraw.joint,PMF.map_comp]
  apply congrArg (fun f => (tapeLaw q.reader.count).map f)
  funext t j
  obtain ⟨_,_,_,leaf⟩ := e.leaf t
  exact leaf.result.all j

#print axioms freshWrites
#print axioms fresh_placed
#print axioms FreshExecution.during_draw
#print axioms FreshExecution.during_leaf
#print axioms FreshExecution.returned
#print axioms FreshExecution.law

end CVPRelease.EndLeaf
