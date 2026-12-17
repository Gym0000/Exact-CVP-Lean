import ExactCVP.ReleaseEmptyTreePrefix

/-! # Exact random opcode count through the route handoff -/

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

open MatrixDraw (Uses)
open LinftySVP.Algorithm (instructionCost space run_halted)

variable {a : Args} {xs : List (Vec a.n)} {P : Program} {s y : State}
  {v : a.Matrix → State} {out final copied ret : a.Label → State} {delay : a.Label → ℕ}

theorem Prepared.coins (r : Prepared P s a v) :
    Uses P s a.prepTicks a.draw.area := by
  obtain ⟨w,ret,first,draw,last⟩ := r.calls
  have f := Uses.of_steps (t := move save) rfl first.steps first.start first.atPC first.returned
  have after (u : State) (hu : u ∈ (run P (MatrixDraw.ticks a.draw) w).support) :
      Uses P u 19 0 := by
    rw [draw.physical] at hu
    obtain ⟨M,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
    have e := (last M).2
    exact Uses.of_steps (t := bridge) rfl e.steps e.start e.atPC e.returned
  rw [Args.prepTicks,Nat.add_assoc]
  simpa only [Nat.zero_add,Nat.add_zero] using f.append first.returned (draw.coins.seq after)

theorem routing_coins {b : RouteBatch.Batch} {z : b.Tape → State}
    (valid : RouteBatch.Valid b) (live : s.halted = false)
    (site : At P s.pc (RouteBatch.code s.pc)) (r : RouteBatch.Physical P s b z) :
    Uses P s (RouteBatch.ticks b) b.len := by
  obtain ⟨w,e⟩ := r.stages
  have f := Uses.of_steps RouteBatch.setup_clean e.setupPath.steps live
    site.first.first e.setupSpan.run
  have placed : At P w.pc (TapeRAM.image TapeRAM.tapeText w.pc) := by
    rw [e.pc]
    exact site.first.second
  have writer := Uses.tape valid.high b.bounds.2.2.2.2.2 e.ready.args e.live placed
  have finish (u : State) (hu : u ∈ (run P (TapeRAM.tapeTicks b.len) w).support) :
      Uses P u (RouteBatch.decodeTicks b) 0 := by
    rw [e.draw.call.law] at hu
    obtain ⟨t,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
    have dec : At P (TapeRAM.tapeOut w t).pc
        (TapeRAM.image RouteBatch.decode (TapeRAM.tapeOut w t).pc) := by
      rw [e.draw.call.pc,e.pc]
      exact site.second
    exact Uses.of_steps RouteBatch.decode_clean (e.suffix t).path.steps (e.draw.call.live t)
      dec (e.suffix t).span.run
  rw [RouteBatch.ticks,Nat.add_assoc]
  simpa only [Nat.zero_add,Nat.add_zero] using f.append e.setupSpan.run (writer.seq finish)

theorem Execution.coins (r : Execution P s a v out final delay)
    (site : At P s.pc (image tree s.pc)) : Uses P s a.fixed (a.draw.area+a.tapeLen) := by
  refine r.start.coins.seq (j := a.routeTicks) (m := a.tapeLen) ?_
  intro u hu
  rw [r.start.run_eq] at hu
  obtain ⟨M,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
  have installed : At P (v M).pc (RouteBatch.code (v M).pc) := by
    rw [r.start.pc]
    exact site.second.first
  rw [← a.route_ticks M]
  exact routing_coins (a.valid r.start.input.high M) (r.start.live M) installed
    (r.online M).toPhysical

namespace Physical
variable (r : Physical P s a xs v out final copied ret delay)
include r

theorem suffix_coins (site : At P s.pc (code s.pc)) (x : a.Label) :
    Uses P (out x) (duration a delay x) 0 := by
  have peel := r.peel x
  have live := (r.online x.1).call.live x.2
  have p : At P (out x).pc (PeelRAM.code (out x).pc) := by
    have pc : (out x).pc = (v x.1).pc+88 := (r.online x.1).call.pc x.2
    rw [pc,r.start.pc]
    exact site.first.first.second.second
  have c : At P (final x).pc (AppendRoots.code (final x).pc) := by
    rw [r.pc]
    exact site.first.second
  have last := r.reset x
  have f := Uses.of_steps PeelRAM.program_clean peel.exactPath.steps live p peel.returned.span.run
  have g := Uses.of_steps AppendRoots.clean (r.copy x).trace.steps (r.live x) c (r.copy_run x)
  have e := Uses.of_steps (t := move restart) rfl
    (last.checked.exactRun last.len).steps last.start last.site last.run_eq
  exact (f.append peel.returned.span.run g).append (r.tail x) e

/-- All arrivals consume full route records even for a zero matrix area.
The deterministic piece has an exact charge as well. -/
theorem charges (site : At P s.pc (code s.pc)) (x : a.Label) :
    (∃ q op, MatrixDraw.Path P s a.fixed q op ∧ q a.fixed = out x ∧
      (out x).time = s.time + ∑ i ∈ Finset.range a.fixed, instructionCost (q i).mem (op i) ∧
      ∑ i ∈ Finset.range a.fixed, MatrixDraw.flipCost (op i) =
        15*a.d*a.r + (a.j+1)*(2*(a.j+1)+1)*a.u) ∧
    Uses P (out x) (duration a delay x) 0 ∧
    RouteKeysRAM.Paid P (out x) (ret x) (duration a delay x) ∧
    RouteKeysRAM.Paid P s (ret x) (a.fixed+duration a delay x) := by
  have live : (out x).halted = false := (r.online x.1).call.live x.2
  obtain ⟨l,h,len,paid⟩ := RouteKeysRAM.paid_of_support (r.reached x) live
  obtain ⟨q,op,tr,endp,cost⟩ := MatrixDraw.path_of_charges h
  rw [len] at tr endp cost
  have counts := r.coins site.first.first q op tr
  rw [Args.tapeLen,a.stride_eq] at counts
  exact ⟨⟨q,op,tr,endp,paid.trans (congrArg (s.time + ·) cost.symm),counts⟩,
    r.suffix_coins site x,RouteKeysRAM.paid_of_run (r.tail_run x) (r.returned x).live,
    RouteKeysRAM.paid_of_support (r.stage.segment.physical _ (mem_exits _ _ x))
      (r.returned x).live⟩

/-- Resource bounds up to each realized return. The initial peak need
not dominate the space of the incoming memory. -/
theorem resources {i : ℕ} (x : a.Label)
    (path : (i ≤ a.fixed ∧ y ∈ (run P i s).support) ∨
      ∃ j ≤ duration a delay x, i = a.fixed+j ∧ y ∈ (run P j (out x)).support) :
    y.halted = false ∧ y.time ≤ s.time+a.charge P.length s.pc ∧
    y.peak ≤ TapeRAM.baseline s + 2*a.charge P.length s.pc ∧
    space y.mem ≤ TapeRAM.baseline s + 2*a.charge P.length s.pc := by
  have here := (r.during x path).1
  have later : ∃ t k, ret t ∈ (run P k y).support := by
    rcases path with ⟨hi,_⟩ | ⟨j,hj,_,mem⟩
    · obtain ⟨w,hw⟩ := (run P (a.fixed-i) y).support_nonempty
      have hw' : w ∈ (run P a.fixed s).support := by
        rw [← Nat.add_sub_of_le hi,run_add]
        exact (PMF.mem_support_bind_iff ..).mpr ⟨y,here,hw⟩
      rw [r.run_eq] at hw'
      obtain ⟨t,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hw'
      refine ⟨t,a.fixed-i+duration a delay t,?_⟩
      rw [run_add]
      exact (PMF.mem_support_bind_iff ..).mpr ⟨_,hw,by rw [r.tail_run]; simp⟩
    · obtain ⟨w,hw⟩ := (run P (duration a delay x-j) y).support_nonempty
      have hw' : w ∈ (run P (duration a delay x) (out x)).support := by
        rw [← Nat.add_sub_of_le hj,run_add]
        exact (PMF.mem_support_bind_iff ..).mpr ⟨y,mem,hw⟩
      rw [r.tail_run] at hw'
      exact ⟨x,_,(PMF.mem_support_pure_iff ..).mp hw' ▸ hw⟩
  obtain ⟨t,k,follow⟩ := later
  have tm := (FasterSVP.RAM.run_mono _ _ _ _ follow).1.trans (r.time_le t)
  have growth := TapeRAM.run_growth here
  have bound : TapeRAM.baseline y ≤ TapeRAM.baseline s + 2*a.charge P.length s.pc := by omega
  refine ⟨?_,tm,(le_max_left ..).trans bound,(le_max_right ..).trans bound⟩
  by_contra bad
  rw [run_halted _ _ _ (Bool.eq_true_of_not_eq_false bad)] at follow
  exact bad (((PMF.mem_support_pure_iff ..).mp follow) ▸ (r.returned t).live)

end Physical

#print axioms Execution.coins
#print axioms Physical.charges
#print axioms Physical.resources
end CVPRelease.EmptyTree
