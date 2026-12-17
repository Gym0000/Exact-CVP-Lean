import ExactCVP.ReleaseMatrixDrawClients

open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm (Memory State Program run run_add bits addressBits)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber

namespace CVPRelease.MatrixDraw

open scoped ENNReal
open LinftySVP.Algorithm (instructionCost)

/-- The contract is about a single placement and a single family of
physical returns. In particular the resource and law witnesses coincide. -/
structure Contract (a : Params) (P : Program) (s : State) (ret : a.Matrix → State) : Prop where
  drawn : Drawn a P s ret
  physical : run P (ticks a) s = (law a.d a.m).map ret
  segment : Flow.Segment P s (ticks a) (TapeRAM.exits (law a.d a.m) ret (ticks a))
  read : (run P (ticks a) s).map (readMatrix a.d a.m) = law a.d a.m
  joint : (run P (ticks a) s).map (readback a.d a.m) =
    (law a.d a.m).map (material a.d a.m a.j)
  tape : (run P (ticks a) s).map (Draw.observe a.p a.area) = TapeRAM.tapeLaw a.area
  mass : ∀ M, (run P (ticks a) s).map (readback a.d a.m) (material a.d a.m a.j M) =
    ((2 : ℝ≥0∞)^a.area)⁻¹
  returned : ∀ M, (ret M).pc = s.pc+108 ∧ (ret M).halted = false ∧
    Resident a M (ret M).mem ∧ (ret M).mem 25 = (a.n : ℤ) ∧
    SameOutside (writes a) s.mem (ret M).mem ∧ Kept a s.mem (ret M).mem ∧
    (ret M).time ≤ s.time + timeBudget a.n a.j a.p.size s.pc.size
  possible : ∀ z ∈ (run P (ticks a) s).support, z = ret (readMatrix a.d a.m z) ∧
    Resident a (readMatrix a.d a.m z) z.mem ∧
    readback a.d a.m z = material a.d a.m a.j (readMatrix a.d a.m z)
  prefixIn : PrefixIn text s.mem (ticks a) (writes a)
  written : WritePrefix P s (ticks a) (writes a)
  frame : ∀ i ≤ ticks a, ∀ z ∈ (run P i s).support, Kept a s.mem z.mem
  resources : TapeRAM.PrefixSafe P s (ticks a)
    (timeBudget a.n a.j a.p.size s.pc.size) (writes a)
  coins : Uses P s (ticks a) a.area
  charged : ∀ M, ∃ q op, Path P s (ticks a) q op ∧ q (ticks a) = ret M ∧
    (ret M).time = s.time + ∑ i ∈ Finset.range (ticks a), instructionCost (q i).mem (op i) ∧
    ∑ i ∈ Finset.range (ticks a), flipCost (op i) = a.area
  resume : ∀ extra, run P (ticks a+extra) s =
    (law a.d a.m).bind fun M => run P extra (ret M)

variable {a : Params} {P : Program} {s : State} {ret : a.Matrix → State}

theorem Drawn.contract (h : Drawn a P s ret) : Contract a P s ret := by
  obtain ⟨w,out,e,rfl⟩ := h
  refine ⟨⟨w,out,e,rfl⟩,e.matrixCall.law,e.segment,e.matrix,e.joint,e.tagged,e.joint_probability,
    ?_,fun _ hz => e.support hz,prefixIn e.high e.input,e.call.writes,
    fun _ hi _ hz => (e.during hi hz).2.2,e.resources,e.coins,e.charges,e.resume⟩
  intro M
  have r := e.returned (encode M)
  exact ⟨r.1,r.2.1,e.resident M,r.2.2.1.stride,r.2.2.2.1,r.2.2.2.2,e.time _⟩

open scoped Classical in
/-- Pointwise law on all full CPU states, including unreachable ones. -/
theorem Contract.state_mass (h : Contract a P s ret) (z : State) :
    run P (ticks a) s z =
      if ret (readMatrix a.d a.m z) = z then ((2 : ℝ≥0∞)^a.area)⁻¹ else 0 := by
  obtain ⟨_,_,e,rfl⟩ := h.drawn
  exact e.state_mass z

open scoped Classical in
/-- The probability of any inconsistent combination of arrays is zero. -/
theorem Contract.readback_mass (h : Contract a P s ret) (y : Snapshot a.d a.m) :
    (run P (ticks a) s).map (readback a.d a.m) y =
      if material a.d a.m a.j y.M = y then ((2 : ℝ≥0∞)^a.area)⁻¹ else 0 := by
  obtain ⟨_,_,e,_⟩ := h.drawn
  exact e.readback_mass y

theorem Contract.matrix_mass (h : Contract a P s ret) (M : a.Matrix) :
    (run P (ticks a) s).map (readMatrix a.d a.m) M = ((2 : ℝ≥0∞)^a.area)⁻¹ := by
  rw [h.read]
  exact law_apply M

/-- The same start, tape return and shear return witness the deterministic
Runs judgments and the randomized segment. -/
theorem Contract.stages (h : Contract a P s ret) :
    ∃ w : State, Runs a.window setup s.mem 20 setupRegs (fun u => u = w.mem ∧ Prepared a u) ∧
      TapeRAM.TapeRun a.window P w a.p a.area ∧
      ∀ M, Runs a.window ShearMatrixRAM.text (TapeRAM.tapeOut w (encode M)).mem
        (shearTicks a) (shearWrites a) (fun u => u = (ret M).mem ∧ Output a (encode M) u) := by
  obtain ⟨w,_,e,rfl⟩ := h.drawn
  exact ⟨w,e.start.runs,e.writer,fun M => (e.deterministic (encode M)).2⟩

theorem spec (high : 257 < a.p) (input : Input a s.mem) (live : s.halted = false)
    (installed : At P s.pc (code s.pc)) : ∃ ret, Contract a P s ret := by
  obtain ⟨ret,h⟩ := placed high input live installed
  exact ⟨ret,h.contract⟩

end CVPRelease.MatrixDraw
