import ExactCVP.ReleaseTreeAppendReturn

/-! # The stopping distribution of the composed kernel -/

noncomputable section
namespace CVPRelease.TreeAppend

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open CVPRelease.Flow (Segment Exit)
open LeafBatch (Job Row Route)
open FlagImage (Stage)
open CVP.IntegerAveraging (Vec)
open TreeEdge (Args floorAddr)
open AppendRoots (cursor Controller)

variable {d r D c : ℕ} {J : Job d r D c} {a : Args} {P : Program} {s z : State}

variable {xs : List (Vec (15*d+r))} {left : ℕ} {x : Exit (List (Vec (15*d+r)))}
    {μ : PMF (Exit (List (Vec (15*d+r))))}

def result {n : ℕ} (f : Exit (TreeEdge.Sample n) → State) (y : Exit (TreeEdge.Sample n)) :
    Exit (List (Vec n)) :=
  ⟨y.value.output,f y,2+(y.ticks+(copyTicks n y.value.output.length+7))⟩

/-- The suffix depends on the realized edge state. The resulting exit
retains the original law even if tape histories collide in the projection. -/
structure Execution (J : Job d r D c) (a : Args) (xs : List (Vec (15*d+r))) (left : ℕ)
    (P : Program) (s : State) (μ : PMF (Exit (List (Vec (15*d+r))))) : Prop where
  segment : Segment P s (ticks J a) μ
  joined : ∃ v ν f, Saved J a P s v ∧ TreeEdge.Execution (inner J) a P v ν ∧
    (∀ y ∈ ν.support, Suffix J a xs left y.value.output P y.state (f y)) ∧ μ = ν.map (result f)

theorem Execution.path (e : Execution J a xs left P s μ) (hx : x ∈ μ.support) :
    Path J a xs left P s x := by
  obtain ⟨v,ν,f,start,edge,all,rfl⟩ := e.joined
  obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
  exact .done start (edge.branch hy) (all y hy)

theorem Execution.law (e : Execution J a xs left P s μ) :
    μ.map Exit.value = TreeEdge.law J a := by
  obtain ⟨v,ν,f,_,edge,_,rfl⟩ := e.joined
  change _ = TreeEdge.law (inner J) a
  rw [PMF.map_comp,← TreeEdge.output_law,← edge.distribution,PMF.map_comp]
  rfl

theorem Execution.fuel_le (e : Execution J a xs left P s μ) (hx : x ∈ μ.support) :
    x.ticks ≤ fuel J a x.value.length := by
  obtain ⟨v,ν,f,_,edge,_,rfl⟩ := e.joined
  obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
  exact Nat.add_le_add_left (Nat.add_le_add_right (edge.segment.bounded y hy) _) _

theorem placed (b : J.Valid) (g : TreeEdge.Layout J a) (i : TreeEdge.Input J a s.mem)
    (res : Reserve J a xs left s.mem) (pc : s.pc = J.pc) (live : s.halted = false)
    (code : At P s.pc (image s.pc)) :
    ∃ μ, Execution J a xs left P s μ := by
  obtain ⟨first,second,_⟩ := sites code
  obtain ⟨v,start⟩ := enter b.layout g i live first
  have mid : v.pc = s.pc+2 := start.move.next
  rw [← mid] at second
  have ok : (inner J).Valid := TreeEdge.relocate b _
  obtain ⟨ν,edge⟩ := TreeEdge.placed ok (inner_matrix g) start.input
    (mid.trans (by rw [pc]; rfl)) start.move.live second
  obtain ⟨f,all⟩ := Adaptive.select_on ν
    (fun y z => Suffix J a xs left y.value.output P y.state z)
    (fun _ hy => finish b.layout g res pc code start (edge.branch hy))
  let tail := fun y : Exit (TreeEdge.Sample (15*d+r)) =>
    PMF.pure (Exit.mk y.value.output (f y) (copyTicks (15*d+r) y.value.output.length+7))
  have follow (y) (hy : y ∈ ν.support) :
      Segment P y.state (copyTicks (15*d+r) a.B+7) (tail y) := by
    have le := (edge.branch hy).output ok.layout
    have seg := (Flow.at_entry P (f y) y.value.output).prepend (all y hy).run_eq
    rw [PMF.pure_map] at seg
    exact seg.weaken (Nat.add_le_add_right (copy_mono le.length) _)
  have joined := (edge.segment.seq (ν := tail) follow).prepend start.move.run_eq
  refine ⟨_,joined,v,ν,f,start,edge,all,?_⟩
  simp only [Flow.sequence,tail,PMF.pure_map,PMF.map_bind]
  rfl

theorem Execution.stage (e : Execution J a xs left P s μ)
    (b : J.Layout) (g : TreeEdge.Layout J a) (res : Reserve J a xs left s.mem)
    (clean : Guest.Clean J.stop s.mem) (pc : s.pc = J.pc) :
    Stage P s (budget J a) (TreeEdge.law J a) (Ret J a xs left s) μ := by
  have pay := linear J a
  refine ⟨e.segment.weaken ((Nat.le_add_right ..).trans pay),e.law,?_⟩
  intro x hx
  have out := (e.path hx).ret b g res clean pc
  exact ⟨out,out.time.trans (Nat.add_le_add_left
    ((price_mono out.capacity).trans ((Nat.le_add_left ..).trans pay)) _)⟩

/-- Joint observation, reading both lists from the same memory. -/
theorem Execution.read_law (e : Execution J a xs left P s μ)
    (b : J.Layout) (g : TreeEdge.Layout J a) (res : Reserve J a xs left s.mem)
    (clean : Guest.Clean J.stop s.mem) (pc : s.pc = J.pc) :
    μ.map (fun x => (PeelRAM.readback (15*d+r) x.state.mem,
      AppendRoots.readback (15*d+r) x.state.mem)) =
    (TreeEdge.law J a).map (fun ys => (ys,xs++ys)) := by
  rw [← e.law,PMF.map_comp]
  apply LeafBatch.map_on
  intro x hx
  have r := ((e.path hx).ret b g res clean pc).read
  exact Prod.ext r.1 r.2

/-- Prescribed mark tapes and a prescribed independent route tape are
realized together through the final transfer, with the exact residual fuel. -/
theorem Execution.realize (e : Execution J a xs left P s μ)
    (ts : List (EndLeaf.Sample J.q)) (len : ts.length = J.k)
    (t : Front.Bits (Front.recordBits 0 (Front.groupBits a.j) a.j * J.k)) :
    ∃ x ∈ μ.support, x.state ∈ (run P x.ticks s).support ∧
      x.value = SplitPaths.collect J.q.M a.j a.B (ts.map (J.q.reader.read J.q.M))
        (SplitPaths.paths (Front.groupBits a.j) a.j J.k t) := by
  obtain ⟨v,ν,f,_,edge,_,eq⟩ := e.joined
  obtain ⟨y,hy,_,val⟩ := edge.realize ts len t
  have hit : result f y ∈ μ.support := by
    rw [eq,PMF.mem_support_map_iff]
    exact ⟨y,hy,rfl⟩
  exact ⟨_,hit,e.segment.physical _ hit,congrArg TreeEdge.Sample.output val⟩

#print axioms placed
#print axioms Execution.path
#print axioms Execution.law
#print axioms Execution.stage
#print axioms Execution.read_law
#print axioms Execution.realize
end CVPRelease.TreeAppend
