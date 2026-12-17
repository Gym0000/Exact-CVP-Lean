import ExactCVP.ReleaseRouteBatchDecode

/-! # One placed randomized computation

The return state includes every counter. The decoder starts directly from
the realized writer exit, with no reset or intermediate memory replacement.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.RouteBatch
open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.PairStream
open Edge (ExactRun)

variable {P : Image} {s y z : CPU} {a : Batch} {m : Mem} {out : a.Tape → CPU}

/-- Append a fixed-duration deterministic continuation to each branch. -/
theorem append_call {α : Type} {W : Window} {i j b d : ℕ} {E F : Finset ℕ}
    {μ : PMF α} {f g : α → CPU} (start : TapeRAM.Call W P s i b E μ f)
    (last : ∀ t, Span W P.length P (f t) (g t) j)
    (pc : ∀ t, (g t).pc = (f t).pc + d) (live : ∀ t, (g t).halted = false)
    (wr : ∀ t, WritePrefix P (f t) j F) :
    TapeRAM.Call W P s (i+j) (b+d) (E ∪ F) μ g := by
  refine ⟨?_,fun t => by rw [pc,start.pc,Nat.add_assoc],live,?_,
    start.bounds.append start.law ?_,Pilot.B.drawWritePrefix_map start.law
      (writePrefix_mono start.writes Finset.subset_union_left)
      (fun t => writePrefix_mono (wr t) Finset.subset_union_right)⟩
  · rw [start.resume]
    change μ.bind _ = μ.bind (fun t => PMF.pure (g t))
    exact congrArg μ.bind (funext fun t => (last t).run)
  · intro t
    have := start.time t
    have := (last t).time
    rw [Nat.mul_add]
    omega
  · intro u hu
    obtain ⟨t,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
    exact (last t).prefix

/-- Certificate of the two breakpoints before the final handoff. -/
structure Stages (P : Image) (s y : CPU) (a : Batch) (out : a.Tape → CPU) : Prop where
  setupPath : ExactRun a.window setup s.mem y.mem (setupTicks a) setupRegs
  setupSpan : Span a.window P.length P s y (setupTicks a)
  pc : y.pc = s.pc+21
  live : y.halted = false
  ready : Ready a y.mem
  draw : TapeRAM.TapeRun a.window P y a.p a.len
  suffix : ∀ t, Suffix P a t (TapeRAM.tapeOut y t) (out t)

/-- The physical return and the two memory-only calls are about the
same states. The middle part is a random call on exactly a.len bits. -/
structure Physical (P : Image) (s : CPU) (a : Batch) (out : a.Tape → CPU) : Prop where
  stages : ∃ y, Stages P s y a out
  call : TapeRAM.Call a.window P s (ticks a) 88 (writes a) (TapeRAM.tapeLaw a.len) out
  handoff : ∀ t, Handoff a t (out t).mem

theorem sites {pc : ℕ} (placed : At P pc (code pc)) :
    At P pc (TapeRAM.image setup pc) ∧
    At P (pc+21) (TapeRAM.image TapeRAM.tapeText (pc+21)) ∧
    At P (pc+36) (TapeRAM.image (block linkOps) (pc+36)) ∧
    At P (pc+41) (RouteTape.listProgram (pc+41)) :=
  ⟨placed.first.first,placed.first.second,placed.second.first,placed.second.second⟩

theorem placed (h : Valid a) (e : Input a s.mem) (live : s.halted = false)
    (installed : At P s.pc (code s.pc)) :
    ∃ out, Physical P s a out := by
  obtain ⟨v,path,r⟩ := setup_exact h e
  obtain ⟨y,mem,pc,ok,spans⟩ := path.steps s rfl
  subst v
  have start : At P s.pc (TapeRAM.image setup s.pc) := installed.first.first
  have span := spans P live start P.length (Pilot.B.drawPlacement_end start (by decide))
  have atTape : At P y.pc (TapeRAM.image TapeRAM.tapeText y.pc) := pc ▸ installed.first.second
  have draw := TapeRAM.tape_run h.high a.bounds.2.2.2.2.2 r.args (ok live) atTape
  have pre := draw.call.prepend span pc (path.writes P s rfl live start)
  have tailSite (t : a.Tape) :
      At P (TapeRAM.tapeOut y t).pc (TapeRAM.image decode (TapeRAM.tapeOut y t).pc) := by
    rw [draw.call.pc,pc]
    exact installed.second
  have suffixes (t : a.Tape) : ∃ z, Suffix P a t (TapeRAM.tapeOut y t) z :=
    decode_placed h (r.keep h (draw.call.frame (TapeRAM.tapeLaw_mem t))) (draw.args t).stop
      (draw.resident t) (draw.call.live t) (tailSite t)
  choose out suffix using suffixes
  have full : TapeRAM.Call a.window P s (ticks a) 88 (writes a) (TapeRAM.tapeLaw a.len) out :=
    append_call pre (fun t => (suffix t).span) (d := 52) (fun t => (suffix t).pc)
      (fun t => (suffix t).live)
      (fun t => (suffix t).path.writes P _ rfl (draw.call.live t) (tailSite t))
  exact ⟨out,⟨⟨y,path,span,pc,ok live,r,draw,suffix⟩,full,
    fun t => (suffix t).out.handoff h e (full.frame (TapeRAM.tapeLaw_mem t))⟩⟩

theorem prefixIn (h : Valid a) (e : Input a m) :
    PrefixIn program m (ticks a) (writes a) := by
  rintro P s rfl live installed
  obtain ⟨_,r⟩ := placed h e live installed
  exact r.call.writes

theorem Physical.runs (r : Physical P s a out) :
    ∃ y, Runs a.window setup s.mem (setupTicks a) setupRegs (fun m => m = y.mem ∧ Ready a m) ∧
      TapeRAM.TapeRun a.window P y a.p a.len ∧
      ∀ t, Runs a.window decode (TapeRAM.tapeOut y t).mem (decodeTicks a) (decodeWrites a)
        (fun m => m = (out t).mem ∧ Handoff a t m) := by
  obtain ⟨y,g⟩ := r.stages
  exact ⟨y,g.setupPath.runs ⟨rfl,g.ready⟩,g.draw,fun t =>
    (g.suffix t).path.runs ⟨rfl,r.handoff t⟩⟩

theorem Physical.frame (r : Physical P s a out) (t : a.Tape) :
    SameOutside (writes a) s.mem (out t).mem :=
  r.call.frame (TapeRAM.tapeLaw_mem t)

theorem Physical.preserve (r : Physical P s a out) {i : ℕ} (hi : i ≤ ticks a)
    (hz : z ∈ (execute P i s).support) (q : ℕ) (high : 256 < q)
    (away : q < a.p ∨ a.free ≤ q) : z.mem q = s.mem q :=
  high_frame (r.call.writes.frame i hi z hz) high away

#print axioms append_call
#print axioms Physical.frame
#print axioms ticks
#print axioms sites
#print axioms placed
#print axioms prefixIn
#print axioms Physical.runs
#print axioms Physical.preserve

end CVPRelease.RouteBatch
