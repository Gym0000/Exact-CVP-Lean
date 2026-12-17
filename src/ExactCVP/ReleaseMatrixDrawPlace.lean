import ExactCVP.ReleaseMatrixDrawSetup

open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm (Memory State Program run run_add bits addressBits)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber

namespace CVPRelease.MatrixDraw

open Edge (ExactRun)

/-- A deterministic part of the call, with the same witness in the
placement-independent and physical execution judgments. -/
structure Stage (W : Window) (t : Text) (P : Program) (s z : State) (k : ℕ)
    (E : Finset ℕ) (post : Memory → Prop) : Prop where
  exactRun : ExactRun W t s.mem z.mem k E
  value : post z.mem
  pc : z.pc = s.pc+(lowered t).size
  live : z.halted = false
  placed : At P s.pc (TapeRAM.image t s.pc)
  span : Span W P.length P s z k
  localSpan : Span W (s.pc+(lowered t).size) P s z k
  written : WritePrefix P s k E

variable {W : Window} {t : Text} {P : Program} {s z : State} {k d : ℕ} {E : Finset ℕ}
    {post : Memory → Prop}

theorem Stage.runs (h : Stage W t P s z k E post) :
    Runs W t s.mem k E (fun v => v = z.mem ∧ post v) :=
  h.exactRun.runs ⟨rfl,h.value⟩

theorem place {u : Memory} (h : ExactRun W t s.mem u k E) (value : post u)
    (live : s.halted = false) (installed : At P s.pc (TapeRAM.image t s.pc))
    (pos : 0 < (lowered t).size) : ∃ z, Stage W t P s z k E post := by
  obtain ⟨z,mem,pc,alive,path⟩ := h.steps s rfl
  subst u
  exact ⟨z,h,value,pc,alive live,installed,
    path P live installed _ (Pilot.B.drawPlacement_end installed pos),
    path P live installed _ le_rfl,h.writes P s rfl live installed⟩

/-- Compose a random exit with a deterministic continuation at every
sample, without resetting clocks or changing the program. -/
theorem follow {α : Type} {μ : PMF α} {out ret : α → State} {j : ℕ} {F : Finset ℕ}
    {result : α → Memory → Prop}
    (h : TapeRAM.Call W P s k d E μ out)
    (tail : ∀ a, Stage W t P (out a) (ret a) j F (result a)) :
    TapeRAM.Call W P s (k+j) (d+(lowered t).size) (E ∪ F) μ ret := by
  refine ⟨?_,?_,fun a => (tail a).live,?_,h.bounds.append h.law ?_,
    Pilot.B.drawWritePrefix_map h.law (writePrefix_mono h.writes Finset.subset_union_left)
      (fun a => writePrefix_mono (tail a).written Finset.subset_union_right)⟩
  · rw [h.resume]
    change _ = μ.bind (fun a => PMF.pure (ret a))
    exact congrArg (PMF.bind μ) (funext fun a => (tail a).span.run)
  · intro a
    rw [(tail a).pc,h.pc,Nat.add_assoc]
  · intro a
    have := (tail a).span.time
    have := h.time a
    rw [Nat.mul_add]
    omega
  · intro u hu
    obtain ⟨a,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
    exact (tail a).span.prefix

variable {a : Params} {v u : Memory}

theorem Pointers.frame {F : Finset ℕ} (h : Pointers a v) (fr : SameOutside F v u)
    (ok : ∀ i, 105 ≤ i → i ≤ 119 → i ∉ F) : Pointers a u :=
  ⟨(fr _ (ok _ (by decide) (by decide))).trans h.matrix,
   (fr _ (ok _ (by decide) (by decide))).trans h.free,
   (fr _ (ok _ (by decide) (by decide))).trans h.tape,
   (fr _ (ok _ (by decide) (by decide))).trans h.shear,
   (fr _ (ok _ (by decide) (by decide))).trans h.diagonal⟩

theorem writer_frame (high : 257 < a.p) (q : ℕ) (lo : 105 ≤ q) (hi : q ≤ 216)
    (away : q ≠ 206 ∧ q ≠ 208) : q ∉ TapeRAM.tapeWrites a.p a.area := by
  simp only [TapeRAM.tapeWrites,TapeRAM.descriptors,TapeRAM.writerRegs,Finset.mem_union,
    Finset.mem_insert,Finset.mem_singleton,mem_rg]
  omega

/-- All seven operands of the shear call refer to the layout computed
before sampling. Its only payload is the just-written tape. -/
theorem handoff (high : 257 < a.p) (h : Prepared a s.mem)
    (draw : TapeRAM.TapeRun a.window P s a.p a.area) (b : a.Tape) :
    ShearMatrixRAM.Input (a.request b) (TapeRAM.tapeOut s b).mem ∧
    Pointers a (TapeRAM.tapeOut s b).mem := by
  have fr := draw.call.frame (TapeRAM.tapeLaw_mem b)
  have g := h.builder.frame fr (fun q lo hi => writer_frame high q (by omega) hi (by omega))
  exact ⟨⟨g.dim,g.cols,g.level,g.tape,g.shear,g.diag,g.raw,draw.tagged b⟩,
    h.saved.frame fr (fun q lo hi => writer_frame high q lo (by omega) (by omega))⟩

/-- Every sample has a complete deterministic materialization certificate. -/
abbrev Built (a : Params) (P : Program) (s z : State) (b : a.Tape) :=
  Stage a.window ShearMatrixRAM.text P (TapeRAM.tapeOut s b) z (shearTicks a)
    (shearWrites a) (ShearMatrixRAM.Result (a.request b) (TapeRAM.tapeOut s b).mem)

theorem build (high : 257 < a.p) (h : Prepared a s.mem)
    (draw : TapeRAM.TapeRun a.window P s a.p a.area)
    (atBody : At P s.pc (TapeRAM.image body s.pc)) (b : a.Tape) :
    ∃ z, Built a P s z b := by
  obtain ⟨_,path,res⟩ := ShearMatrixRAM.exact_run (a.layout high b) (handoff high h draw b).1
  refine place (post := ShearMatrixRAM.Result (a.request b) (TapeRAM.tapeOut s b).mem)
    path.toExactRun res (draw.call.live b) ?_ (by decide)
  rw [draw.call.pc]
  exact atBody.second

end CVPRelease.MatrixDraw
