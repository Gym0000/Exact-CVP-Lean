import ExactCVP.ReleaseTreeEdgeLayout

/-! # Calling interfaces on the same sample

The occurrences of state and memory in these judgments identify the
actual intermediate return values, including the adapter and peel.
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

variable {a : Args} {y : Exit (Sample (15*d+r))} {ν : PMF (Exit (Sample (15*d+r)))}

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

/-- Every return factors at the two live boundaries. Both library runs
end at exactly the memory returned by the corresponding placed call. -/
theorem Branch.calls (p : Branch J a P s y) :
    ∃ x : Exit (List (Row (15*d+r))), ∃ v w : State,
    let u := batch J a x.value
    ∃ t : u.Tape, ∃ k,
      LeafBatch.History J P s x ∧ x.state ∈ (run P x.ticks s).support ∧
      Link J a P x v ∧ run P 11 x.state = PMF.pure v ∧
      Runs (win J a) adapter x.state.mem 11 regs
        (fun m => m = v.mem ∧ RouteBatch.Input u m ∧ AppendRegs a m) ∧
      PrefixIn adapter x.state.mem 11 regs ∧ SameOutside regs x.state.mem v.mem ∧
      At P v.pc (RouteBatch.onlineCode v.pc) ∧
      PrefixIn RouteBatch.program v.mem (RouteBatch.ticks u) (RouteBatch.writes u) ∧
      WritePrefix P v (RouteBatch.ticks u) (RouteBatch.writes u) ∧
      w ∈ (run P (RouteBatch.ticks u) v).support ∧ w.pc = J.pc+664 ∧
      RouteBatch.Handoff u t w.mem ∧ SameOutside (RouteBatch.writes u) v.mem w.mem ∧
      At P w.pc (PeelRAM.code w.pc) ∧ run P k w = PMF.pure y.state ∧
      Runs (PeelRAM.capacity (u.source t) a.B) PeelRAM.program w.mem
        (PeelRAM.tickBound (u.source t) a.B) (PeelRAM.arena (u.source t) a.B)
        (fun m => m = y.state.mem ∧ PeelRAM.Output (u.source t) a.B m) ∧
      PrefixIn PeelRAM.program w.mem k (PeelRAM.writes (u.source t) a.B) ∧
      SameOutside (PeelRAM.writes (u.source t) a.B) w.mem y.state.mem ∧
      y.ticks = x.ticks + (11 + (RouteBatch.ticks u + k)) ∧
      y.value = label u t ∧ TapeRAM.Resident y.state.mem J.stop t := by
  cases p with
  | @done x v out final dur hist physical l site call t =>
    obtain ⟨linkRun,pre,fr⟩ := l.runs
    have path := (call.peel t).path
    have loc : At P (out t).pc (PeelRAM.code (out t).pc) := by
      rw [call.call.pc]; exact site.second
    exact ⟨x,v,out t,t,dur t,hist,physical,l,l.paid.returned,linkRun,pre,fr,site,
      RouteBatch.prefixIn l.valid l.input,call.call.writes,call.call.physical (TapeRAM.tapeLaw_mem t),
      by rw [call.call.pc,l.pc],call.handoff t,call.toPhysical.frame t,loc,
      path.returned.span.run,(call.peel_runs t).1,path.exactPath.writes,path.exactPath.frame,
      rfl,rfl,(call.stored l.valid t).1⟩

/-- Give a witness for every combination of supported marks and routing
bits. The mark tapes may collide in their decoded values. -/
theorem Execution.realize (e : Execution J a P s ν)
    (ts : List (EndLeaf.Sample J.q)) (len : ts.length = J.k)
    (t : Front.Bits (Front.recordBits 0 (Front.groupBits a.j) a.j * J.k)) :
    ∃ y ∈ ν.support, y.state ∈ (run P y.ticks s).support ∧
      y.value = observe J a (ts.map (J.q.reader.read J.q.M))
        (SplitPaths.paths (Front.groupBits a.j) a.j J.k t) := by
  let xs := ts.map (J.q.reader.read J.q.M)
  have marks : xs ∈ (markLaw J).support := by
    have dist : (LeafBatch.tapeProduct J.q J.k).map (List.map (J.q.reader.read J.q.M)) =
        markLaw J := (LeafBatch.image_law ..).trans (TreeLaw.marks ..)
    rw [← dist,PMF.mem_support_map_iff]
    exact ⟨ts,by rw [← len]; exact LeafBatch.tapes_supported J.q ts,rfl⟩
  let rs := SplitPaths.paths (Front.groupBits a.j) a.j J.k t
  have hit : observe J a xs rs ∈ (ν.map Exit.value).support := by
    rw [e.distribution,jointLaw,PMF.mem_support_bind_iff]
    refine ⟨xs,marks,?_⟩
    rw [conditional,SplitPaths.routeWords,PMF.map_comp,PMF.mem_support_map_iff]
    exact ⟨t,TapeRAM.tapeLaw_mem t,rfl⟩
  obtain ⟨w,hw,val⟩ := (PMF.mem_support_map_iff ..).mp hit
  exact ⟨w,hw,e.segment.physical w hw,val⟩

/-- The caller may already own any dense prefix below the first writable
array. No coefficient width assumption is needed to keep that prefix. -/
theorem Ret.accumulator {xs old : List (Row (15*d+r))} (o : Ret J a s xs z)
    (data : WordsAt s.mem a.acc (cw old)) (hi : 256 < a.acc)
    (before : a.acc+old.length*(15*d+r) ≤ floorAddr J) :
    WordsAt z.mem a.acc (cw old) := by
  intro i
  have idx := i.isLt.trans_eq (PickRow.flat_length old)
  exact (o.old _ (by omega) (by omega)).trans (data i)

#print axioms Branch.calls
#print axioms Execution.realize
#print axioms Ret.accumulator

end CVPRelease.TreeEdge
