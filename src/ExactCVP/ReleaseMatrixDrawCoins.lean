import ExactCVP.ReleaseMatrixDrawTrace

open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm (Memory State Program run run_add bits addressBits)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber

namespace CVPRelease.MatrixDraw

open LinftySVP.Algorithm (Instr coin constState run_one step_const instructionCost)
open Pilot.B

variable {P : Program} {s : State} {W : Window} {p L : ℕ}

theorem Uses.edge {target : ℕ} (live : s.halted = false)
    (placed : At P s.pc [.const ctl 1,.jmpPos ctl target]) : Uses P s 2 0 := by
  have a : P[s.pc]? = some (.const ctl 1) := by simpa using placed 0 (by simp)
  have b : P[(constState s ctl 1).pc]? = some (.jmpPos ctl target) := by
    change P[s.pc+1]? = _
    simpa using placed 1 (by simp)
  have step : run P 1 s = PMF.pure (constState s ctl 1) := by
    rw [run_one,step_const P s ctl 1 live a]
  exact (Uses.single (s := s) a).append step (Uses.single b)

theorem Uses.after_bit (high : 257 < p) (top : p+(L+1) ≤ W.hi) (h : DrawReady p (L+1) s.mem)
    (placed : At P s.pc (TapeRAM.image drawLoop s.pc)) (b : Bool) :
    Uses P (drawBit (drawTest s) b) 6 0 := by
  have atLoop : At P s.pc (fragment ctl (.whilePos 21 (lowered drawBody)) s.pc) := placed
  obtain ⟨_,_,atBody,back⟩ := atLoop.whileParts
  let x := drawBit (drawTest s) b
  have xpc : x.pc = s.pc+3+1 := congrArg (·+1) (drawTest_on h)
  have st : At P x.pc (TapeRAM.image (block drawStoreOps) x.pc) := by
    rw [xpc]
    exact atBody.second
  have ok := drawStore_ok high top h b
  obtain ⟨sp,_,pc,live,_⟩ := DrawBlock.placed (s := x) ok rfl st (drawPlacement_end st (by decide))
  have start := Uses.of_steps (t := block drawStoreOps) (s := x) rfl
    (Steps.block drawStoreOps ok.safe) rfl st sp.run
  have edge : At P (drawExec drawStoreOps x).pc [.const ctl 1,.jmpPos ctl s.pc] := by
    rw [pc,xpc]
    exact back
  exact start.append sp.run (Uses.edge live edge)

theorem Uses.loop (high : 257 < p) (top : p+L ≤ W.hi) (h : DrawReady p L s.mem)
    (live : s.halted = false) (placed : At P s.pc (TapeRAM.image drawLoop s.pc)) :
    Uses P s (drawLoopTicks L) L := by
  induction L generalizing s p with
  | zero =>
    have atLoop : At P s.pc (fragment ctl (.whilePos 21 (lowered drawBody)) s.pc) := placed
    obtain ⟨jump,exitAt,_,_⟩ := atLoop.whileParts
    have off : ¬0 < s.mem 21 := by rw [h.left]; omega
    have pc : (drawTest s).pc = s.pc+1 := by simp [drawTest,LinftySVP.Algorithm.Structured.testState_pc,off]
    have edge : At P (drawTest s).pc [.const ctl 1,.jmpPos ctl (s.pc+(lowered drawBody).size+5)] :=
      pc.symm ▸ exitAt
    exact (Uses.single (s := s) jump).append (test_run live jump)
      (Uses.edge (s := drawTest s) rfl edge)
  | succ L ih =>
    have atLoop : At P s.pc (fragment ctl (.whilePos 21 (lowered drawBody)) s.pc) := placed
    obtain ⟨jump,_,atBody,_⟩ := atLoop.whileParts
    have atCoin : At P (drawTest s).pc
        (fragment ctl (.atom (.fairBit 23)) (drawTest s).pc) := by
      rw [drawTest_on h]
      exact atBody.first
    have fetch : P[(drawTest s).pc]? = some (.randBit 23) := by
      exact atCoin 0 (by change 0 < 1; decide)
    have law : run P 1 (drawTest s) = coin.map (drawBit (drawTest s)) :=
      run_atom P ctl (.fairBit 23) (drawTest s) rfl atCoin
    have tail (u) (hu : u ∈ (run P 1 (drawTest s)).support) :
        Uses P u (6+drawLoopTicks L) L := by
      rw [law] at hu
      obtain ⟨b,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
      obtain ⟨sp,_,pc,ok,_,ready⟩ := drawNext_ok high top h placed b
      have more := ih (s := drawNext s b) (p := p+1) (by omega) (by omega) ready ok
        (pc.symm ▸ placed)
      simpa only [Nat.zero_add] using (Uses.after_bit high top h placed b).append sp.run more
    have bodyUse := (Uses.single (s := drawTest s) fetch).seq tail
    rw [show drawLoopTicks (L+1) = 1+(1+(6+drawLoopTicks L)) by unfold drawLoopTicks; omega]
    simpa only [flipCost,Nat.zero_add,Nat.add_comm 1 L] using
      (Uses.single (s := s) jump).append (test_run live jump) bodyUse

theorem Uses.tape (high : 257 < p) (top : p+L ≤ W.hi) (h : TapeRAM.Args s.mem p L)
    (live : s.halted = false) (placed : At P s.pc (TapeRAM.image TapeRAM.tapeText s.pc)) :
    Uses P s (TapeRAM.tapeTicks L) L := by
  obtain ⟨sp,_,ok,ready,_,atDraw⟩ := TapeRAM.tape_transition high top h live placed
  have desc := Uses.of_steps (t := block TapeRAM.descriptorOps) rfl
    (Steps.block _ (TapeRAM.descriptor_ok high top h).safe) live placed.first sp.run
  let w := TapeRAM.writerEntry s
  have atInit : At P w.pc (TapeRAM.image (block drawInitOps) w.pc) := atDraw.first
  have init := drawInit_ok high top ready.start ready.stop
  obtain ⟨start,_,pc,alive,r⟩ := DrawBlock.placed (s := w) init ok atInit
    (drawPlacement_end atInit (by decide))
  have initUse := Uses.of_steps (t := block drawInitOps) rfl (Steps.block _ init.safe)
    ok atInit start.run
  have loopUse := Uses.loop high top r alive (P := P) (pc.symm ▸ atDraw.second)
  simpa only [Nat.zero_add,TapeRAM.tapeTicks,drawTicks,show TapeRAM.descriptorOps.length = 2 from rfl,
    show drawInitOps.length = 3 from rfl] using desc.append sp.run (initUse.append start.run loopUse)

namespace Execution
variable {a : Params} {w : State} {out : a.Tape → State} (e : Execution a P s w out)
include e

/-- Count random opcodes along every path, including the zero-area exit. -/
theorem coins : Uses P s (ticks a) a.area := by
  have front := Uses.of_steps setup_clean e.start.exactRun.steps e.live e.start.placed e.start.span.run
  have writer := Uses.tape e.high a.top e.start.value.writer e.start.live (P := P) e.atBody.first
  have last (u) (hu : u ∈ (run P (TapeRAM.tapeTicks a.area) w).support) :
      Uses P u (shearTicks a) 0 := by
    rw [e.writer.call.law] at hu
    obtain ⟨b,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
    have st := e.built b
    exact Uses.of_steps ShearMatrixRAM.clean st.exactRun.steps (e.writer.call.live b)
      st.placed st.span.run
  simpa only [ticks,Nat.zero_add,Nat.add_zero] using front.append e.start.span.run (writer.seq last)

/-- The price identity and random opcode count hold on one and the same
trace of the complete placed program for each possible matrix. -/
theorem charges (M : a.Matrix) :
    let z := finish (a := a) out M
    ∃ q op, Path P s (ticks a) q op ∧ q (ticks a) = z ∧
      z.time = s.time + ∑ i ∈ Finset.range (ticks a), instructionCost (q i).mem (op i) ∧
      ∑ i ∈ Finset.range (ticks a), flipCost (op i) = a.area := by
  obtain ⟨xs,h,len,paid⟩ := RouteKeysRAM.paid_of_support (e.matrixCall.physical (law_mem M))
    (e.matrixCall.live M)
  obtain ⟨q,op,tr,endp,cost⟩ := path_of_charges h
  rw [len] at tr endp cost
  exact ⟨q,op,tr,endp,paid.trans (congrArg (s.time + ·) cost.symm),e.coins _ _ tr⟩

end Execution

end CVPRelease.MatrixDraw
