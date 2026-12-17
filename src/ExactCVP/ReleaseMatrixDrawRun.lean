import ExactCVP.ReleaseMatrixDrawPlace

open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm (Memory State Program run run_add bits addressBits)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber

namespace CVPRelease.MatrixDraw

/-- The state after setup is common to all samples. The deterministic
postprocessing starts at the actual tape exit for that sample. -/
structure Execution (a : Params) (P : Program) (s w : State) (out : a.Tape → State) : Prop where
  high : 257 < a.p
  input : Input a s.mem
  live : s.halted = false
  start : Stage a.window setup P s w 20 setupRegs (Prepared a)
  atBody : At P w.pc (TapeRAM.image body w.pc)
  writer : TapeRAM.TapeRun a.window P w a.p a.area
  built : ∀ b, Built a P w (out b) b
  call : TapeRAM.Call a.window P s (ticks a) 108 (writes a) (TapeRAM.tapeLaw a.area) out

variable {a : Params} {P : Program} {s w : State} {out : a.Tape → State}

theorem execute (high : 257 < a.p) (h : Input a s.mem) (live : s.halted = false)
    (installed : At P s.pc (code s.pc)) :
    ∃ w out, Execution a P s w out := by
  obtain ⟨_,init,ready⟩ := setup_exact high h
  obtain ⟨w,start⟩ := place (post := Prepared a) init ready live installed.first (by decide)
  have atBody : At P w.pc (TapeRAM.image body w.pc) := by
    rw [start.pc]
    exact installed.second
  have writer := TapeRAM.tape_run high a.top start.value.writer start.live atBody.first
  choose out built using build high start.value writer atBody
  have rest := follow (t := ShearMatrixRAM.text) (j := shearTicks a) (F := shearWrites a)
    (result := fun b => ShearMatrixRAM.Result (a.request b) (TapeRAM.tapeOut w b).mem)
    writer.call built
  exact ⟨w,out,high,h,live,start,atBody,writer,built,rest.prepend start.span start.pc start.written⟩

theorem prefixIn {v : Memory} (high : 257 < a.p) (h : Input a v) :
    PrefixIn text v (ticks a) (writes a) := by
  rintro P s rfl live placed
  obtain ⟨_,_,e⟩ := execute high h live placed
  exact e.call.writes

/-- Logical and physical output for one bit string. The tagged source is
still an input to the shear routine after it returns. -/
structure Output (a : Params) (b : a.Tape) (v : Memory) : Prop where
  pointers : Pointers a v
  input : ShearMatrixRAM.Input (a.request b) v
  arrays : ShearMatrixRAM.Output (a.request b) v
  stride : v 25 = a.n

namespace Execution
variable (e : Execution a P s w out)
include e

theorem handover (b : a.Tape) :
    ShearMatrixRAM.Input (a.request b) (TapeRAM.tapeOut w b).mem ∧
    Pointers a (TapeRAM.tapeOut w b).mem :=
  handoff e.high e.start.value e.writer b

theorem output (b : a.Tape) : Output a b (out b).mem := by
  have r := (e.built b).value
  have p := (e.handover b).2.frame r.frame
    (fun q lo hi => (a.layout e.high b).reg q (by omega) (by omega))
  exact ⟨p,r.ready.toInput,r.output,r.ready.dimN⟩

theorem during {i : ℕ} (hi : i ≤ ticks a) {v : State} (hv : v ∈ (run P i s).support) :
    v.halted = false ∧ SameOutside (writes a) s.mem v.mem ∧ Kept a s.mem v.mem := by
  have f := e.call.prefix_safe hi hv
  exact ⟨f.1,f.2.1,keep e.high f.2.1⟩

theorem returned (b : a.Tape) :
    (out b).pc = s.pc+108 ∧ (out b).halted = false ∧ Output a b (out b).mem ∧
    SameOutside (writes a) s.mem (out b).mem ∧ Kept a s.mem (out b).mem :=
  ⟨e.call.pc b,e.call.live b,e.output b,(e.during le_rfl (e.call.physical
    (TapeRAM.tapeLaw_mem b))).2⟩

/-- During the entire shear computation the saved pointers, input words
and tagged tape remain intact, including when a region has zero length. -/
theorem shear_prefix (b : a.Tape) {i : ℕ} (hi : i ≤ shearTicks a) {v : State}
    (hv : v ∈ (run P i (TapeRAM.tapeOut w b)).support) :
    Pointers a v.mem ∧ ShearMatrixRAM.Input (a.request b) v.mem := by
  have fr := (e.built b).written.frame _ hi _ hv
  have l := a.layout e.high b
  exact ⟨(e.handover b).2.frame fr (fun q lo up => l.reg q (by omega) (by omega)),
    (e.handover b).1.frame l fr⟩

theorem deterministic (b : a.Tape) :
    Runs a.window setup s.mem 20 setupRegs (fun u => u = w.mem ∧ Prepared a u) ∧
    Runs a.window ShearMatrixRAM.text (TapeRAM.tapeOut w b).mem (shearTicks a)
      (shearWrites a) (fun u => u = (out b).mem ∧ Output a b u) := by
  exact ⟨e.start.runs,(e.built b).exactRun.runs ⟨rfl,e.output b⟩⟩

end Execution

end CVPRelease.MatrixDraw
