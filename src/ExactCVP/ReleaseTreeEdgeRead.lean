import ExactCVP.ReleaseTreeEdgeReturn

/-! # Observing both batches and the collected result in the final memory -/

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

variable {a : Args} {y : Exit (Sample (15*d+r))} {ν : PMF (Exit (Sample (15*d+r)))}

def read (J : Job d r D c) (a : Args) (m : Memory) : Sample (15*d+r) :=
  ⟨List.ofFn (Edge.tableView m J.dst J.k (15*d+r)),
    List.ofFn (fun i : Fin J.k => (m (pathBase J a+i.val)).toNat),
    PeelRAM.readback (15*d+r) m⟩

theorem Branch.read_eq (p : Branch J a P s y) (b : J.Layout) :
    read J a y.state.mem = y.value := by
  cases p with
  | @done x v out final dur hist _ l _ call t =>
    have len := (hist.result b).length
    let u := batch J a x.value
    have data : Edge.tableView (final t).mem J.dst x.value.length (15*d+r) = x.value.get := by
      funext i k
      have idx := Edge.flat_bound i k
      have := idx.trans_eq (congrArg (· * (15*d+r)) len)
      have low := b.high
      have below : J.dst + i.val*(15*d+r) + k.val < J.stop := by
        unfold Job.stop Job.ptr
        omega
      exact (call.preserve t (by omega) (.inl below)).trans (l.input.coeff i k)
    have path : List.ofFn (fun i : Fin J.k => ((final t).mem (pathBase J a+i.val)).toNat) =
        SplitPaths.paths u.l u.j u.u t := by
      change _ = (u.records t).map RouteWord.route
      rw [← u.route_order,← pathBase_eq len,← len]
      apply congrArg List.ofFn
      funext i
      exact (congrArg Int.toNat ((call.stored l.valid t).2 i)).trans (Int.toNat_natCast _)
    change read J a (final t).mem = label u t
    erw [read,path,← len,data,(call.peel t).value]; rfl

theorem Branch.shape (p : Branch J a P s y) (b : J.Layout) :
    y.value.marks.length = J.k ∧ y.value.paths.length = J.k ∧
    y.value.output = SplitPaths.collect J.q.M a.j a.B y.value.marks y.value.paths := by
  cases p with
  | @done x v out final dur hist _ l _ call t =>
    have len := (hist.result b).length
    exact ⟨List.length_ofFn.trans len,by
      change ((batch J a x.value).records t |>.map RouteWord.route).length = _
      rw [List.length_map,RouteBatch.Batch.records_length]; exact len,TreeLaw.result_eq t⟩

theorem Execution.read_law (e : Execution J a P s ν) (b : J.Layout) :
    ν.map (fun y => read J a y.state.mem) = jointLaw J a := by
  rw [← e.distribution]
  exact LeafBatch.map_on fun _ hy => (e.branch hy).read_eq b

theorem Execution.readback_law (e : Execution J a P s ν) (b : J.Layout) :
    ν.map (fun y => PeelRAM.readback (15*d+r) y.state.mem) = law J a := by
  rw [← output_law,← e.read_law b,PMF.map_comp]
  rfl

theorem Execution.independent (e : Execution J a P s ν) (b : J.Layout) :
    ν.map (fun y => ((read J a y.state.mem).marks,(read J a y.state.mem).paths)) =
      (markLaw J).bind (fun xs => (SplitPaths.routeWords a.j J.k).map fun rs => (xs,rs)) := by
  have h := congrArg (PMF.map (fun w => (w.marks,w.paths))) (e.read_law b)
  simp only [PMF.map_comp,jointLaw,conditional,PMF.map_bind] at h
  exact h

/-- Drop only the mathematical labels for the two input batches. -/
def project {n : ℕ} (y : Exit (Sample n)) : Exit (List (Row n)) :=
  ⟨y.value.output,y.state,y.ticks⟩

theorem Execution.stage (e : Execution J a P s ν) (b : J.Layout) (g : Layout J a)
    (raw : Raw J a s.mem) (pc : s.pc = J.pc) :
    Stage P s (budget J a) (law J a) (Ret J a s) (ν.map project) := by
  have cost := linear J a
  refine ⟨(e.segment.map Sample.output).weaken ((Nat.le_add_right ..).trans cost),?_,?_⟩
  · rw [PMF.map_comp,← output_law,← e.distribution,PMF.map_comp]; rfl
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    have p := e.branch hw
    have ret := p.ret b g raw pc
    exact ⟨ret,(p.account b).time.trans (Nat.add_le_add_left
      ((price_mono ret.length).trans ((Nat.le_add_left ..).trans cost)) _)⟩

theorem Execution.joint_stage (e : Execution J a P s ν) (b : J.Layout) (g : Layout J a)
    (raw : Raw J a s.mem) (pc : s.pc = J.pc) :
    Stage P s (budget J a) (jointLaw J a)
      (fun w z => Ret J a s w.output z ∧ read J a z.mem = w) ν := by
  have cost := linear J a
  refine ⟨e.segment.weaken ((Nat.le_add_right ..).trans cost),e.distribution,?_⟩
  intro w hw
  have p := e.branch hw
  have ret := p.ret b g raw pc
  exact ⟨⟨ret,p.read_eq b⟩,(p.account b).time.trans (Nat.add_le_add_left
    ((price_mono ret.length).trans ((Nat.le_add_left ..).trans cost)) _)⟩

#print axioms read
#print axioms project
#print axioms Branch.read_eq
#print axioms Branch.shape
#print axioms Execution.read_law
#print axioms Execution.readback_law
#print axioms Execution.independent
#print axioms Execution.stage
#print axioms Execution.joint_stage

end CVPRelease.TreeEdge
