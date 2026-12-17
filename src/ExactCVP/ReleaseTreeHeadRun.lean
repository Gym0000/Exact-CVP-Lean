import ExactCVP.ReleaseTreeHeadWire

/-! # Relocatable execution through the actual return of the ports setup -/

namespace CVPRelease.TreeHead

open LinftySVP.Algorithm (Memory State Program bits run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber
open EndLeaf (Request)

open Transfers (loaded ops touched)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

variable {d r D c : ℕ} {a : Args} {q : Request d r D c} {M : Maps (15*d) r}
    {m u v : Memory} {P : Program} {s t z : State}

variable {w : State} {out mid ret : Maps (15*d) r → State}

abbrev Copy (xs : List Transfers.Link) (b : ℕ) (P : Program) (s t : State) :=
  ScheduleRAM.Return P (ops xs) b (xs.length+1) (touched xs) s t

/-- All branches start at the same paid save and matrix draw. -/
structure Start (a : Args) (q : Request d r D c) (P : Program) (s t : State)
    (out : Maps (15*d) r → State) : Prop where
  entry : Entry a q s.mem
  copy : Copy save (saveWidth a d r) P s t
  loaded : loaded save s.mem t.mem
  draw : MatrixDraw.Contract (a.draw d r) P t out

theorem start (h : Entry a q s.mem) (live : s.halted = false)
    (site : Guest.Placed P s.pc (Transfers.program save s.pc))
    (atDraw : At P (s.pc+8) (MatrixDraw.code (s.pc+8))) :
    ∃ t out, Start a q P s t out := by
  obtain ⟨t,copy,_,l⟩ := Transfers.execute save_valid h.header.bounded live site
  have hi : 257 < (a.draw d r).p := lt_of_lt_of_le (by decide) h.fit.high
  obtain ⟨out,draw⟩ := MatrixDraw.spec hi (h.header.input copy.frame) copy.live
    (P := P) (by rw [copy.next]; exact atDraw)
  exact ⟨t,out,h,copy,l,draw⟩

theorem Start.exit (h : Start a q P s t out) (M : Maps (15*d) r) :
    DrawExit a q M s.mem (out M).mem :=
  h.entry.afterDraw h.loaded h.copy.frame (h.draw.drawn.result M).2.1 (h.draw.drawn.resident M)

theorem Start.pc (h : Start a q P s t out) (M : Maps (15*d) r) :
    (out M).pc = s.pc+116 := by
  rw [h.draw.drawn.call.pc M,h.copy.next]
  rfl

/-- Both copies are certified by the library's straight-line Runs rule,
with a trace and exact price for the same input and output states. -/
structure Wired (a : Args) (q : Request d r D c) (P : Program) (s t : State)
    (out mid : Maps (15*d) r → State) : Prop extends Start a q P s t out where
  second : ∀ M, Copy wire (wireWidth a q) P (out M) (mid M)
  loadedWire : ∀ M, Transfers.loaded wire (out M).mem (mid M).mem

theorem Start.connect (h : Start a q P s t out)
    (site : Guest.Placed P (s.pc+116) (Transfers.program wire (s.pc+116))) :
    ∃ mid, Wired a q P s t out mid := by
  have each (M : Maps (15*d) r) := Transfers.execute wire_valid
    (wire_bounded h.entry.fit (h.exit M).regs (h.exit M).marks (h.exit M).resident.pointers)
    (h.draw.drawn.call.live M) (P := P) (by rw [h.pc]; exact site)
  choose mid r using each
  exact ⟨mid,h,fun M => (r M).1,fun M => (r M).2.2⟩

theorem Wired.result (h : Wired a q P s t out mid) (M : Maps (15*d) r) :
    Kept a q M s.mem (mid M).mem ∧
      (LeafPorts.params (keyed q M) (a.bases d r) a.k).Regs (mid M).mem :=
  (h.exit M).wired h.entry.fit.high (h.second M).frame (h.loadedWire M)

theorem Wired.pcWire (h : Wired a q P s t out mid) (M : Maps (15*d) r) :
    (mid M).pc = s.pc+130 := by
  rw [(h.second M).next,h.pc]
  rfl

/-- The exact condition for already resident reverse rows. -/
structure ReadyRows (a : Args) (q : Request d r D c) (m : Memory) : Prop where
  room : a.rows + c * (2+2*(15*d+r)) ≤ a.p
  data : ∀ M, WordsAt m a.rows (keyed q M).base.leaf.problem.rows

theorem Wired.input (h : Wired a q P s t out mid) (rows : ReadyRows a q s.mem)
    (M : Maps (15*d) r) : LeafPorts.Input (keyed q M) (a.bases d r) a.k (mid M).mem := by
  obtain ⟨kept,regs⟩ := h.result M
  have b := h.entry.fit
  exact ⟨regs,h.entry.arrays kept.earlier (kept.earlier.words b.rowsHigh rows.room
    (keyed q M).base.leaf.problem.rows_length (rows.data M)) kept.resident⟩

/-- This specializes the real LeafPorts execution including its loads,
clock trace, prefix bounds and all handoff words. -/
structure Execution (a : Args) (q : Request d r D c) (P : Program) (s t : State)
    (out mid ret : Maps (15*d) r → State) : Prop extends Wired a q P s t out mid where
  ports : ∀ M, LeafPorts.Execution (keyed q M) (a.bases d r) a.k P (mid M) (ret M)

theorem execute (h : Entry a q s.mem) (rows : ReadyRows a q s.mem)
    (live : s.halted = false) (site : At P s.pc (image s.pc)) :
    ∃ t out mid ret, Execution a q P s t out mid ret := by
  obtain ⟨f,g,l,n⟩ := placement site
  obtain ⟨t,out,st⟩ := start h live f g
  obtain ⟨mid,wd⟩ := st.connect l
  have grow : a.p ≤ (a.draw d r).next := by
    rw [MatrixDraw.Params.next_eq]
    exact ((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..)
  have each (M : Maps (15*d) r) := LeafPorts.placed (q := keyed q M) h.valid.positive
    (h.fit.layout M h.fit.rowsHigh (rows.room.trans grow) le_rfl) (wd.input rows M) (wd.second M).live
    (P := P) (by rw [wd.pcWire]; exact n)
  choose ret ports using each
  exact ⟨t,out,mid,ret,wd,ports⟩

def ticks (a : Args) (q : Request d r D c) :=
  8 + (MatrixDraw.ticks (a.draw d r) + (14 + LeafPorts.ticks (LeafPorts.mass q)))

def batch (a : Args) (q : Request d r D c) (M : Maps (15*d) r) (pc : ℕ) :=
  LeafPorts.job (keyed q M) (a.bases d r) a.k (pc+130)

/-- A single physical exit gives both the producer input and the
unmodified raw matrix for the subsequent routing pass. -/
structure Post (a : Args) (q : Request d r D c) (s : State) (M : Maps (15*d) r)
    (z : State) : Prop extends Kept a q M s.mem z.mem where
  pc : z.pc = s.pc+165
  live : z.halted = false
  valid : (batch a q M s.pc).Valid
  input : (batch a q M s.pc).Input z.mem
  ports : LeafPorts.Input (keyed q M) (a.bases d r) a.k z.mem
  output : (LeafPorts.params (keyed q M) (a.bases d r) a.k).Output (LeafPorts.mass q) z.mem

namespace Execution
variable (e : Execution a q P s t out mid ret)
include e

theorem post (M : Maps (15*d) r) : Post a q s M (ret M) := by
  have x := e.ports M
  have f := x.call.paid.frame
  have good := e.entry.valid
  have kept := (e.result M).1.keep e.entry.fit.high
    (fun i lo hi => f i (by rw [LeafPorts.mem_writes]; omega))
    (fun i hi _ => f i (LeafPorts.high_out hi))
  have ready := x.ready
  rw [e.pcWire] at ready
  exact ⟨kept,by rw [x.call.exit_pc,e.pcWire],x.call.paid.live,
    x.layout.valid good.full good.positive good.original _ _,ready,x.input.frame x.layout f,
    x.call.out⟩

theorem path (M : Maps (15*d) r) :
    run P (14 + LeafPorts.ticks (LeafPorts.mass q)) (out M) = PMF.pure (ret M) := by
  rw [run_add,show run P 14 (out M) = PMF.pure (mid M) from (e.second M).run_eq,PMF.pure_bind]
  exact (e.ports M).call.paid.returned

theorem physical :
    run P (ticks a q) s = (MatrixDraw.law d r).map ret := by
  rw [ticks,run_add,show run P 8 s = PMF.pure t from e.copy.run_eq,PMF.pure_bind,e.draw.resume]
  exact congrArg (PMF.bind (MatrixDraw.law d r)) (funext e.path)

theorem written : WritePrefix P s (ticks a q) (writes (a.draw d r)) := by
  refine writePrefix_append e.copy.run_eq (writePrefix_mono e.copy.prefix_writes
    Finset.subset_union_left) (writePrefix_mono ?_ Finset.subset_union_right)
  refine Pilot.B.drawWritePrefix_map e.draw.physical
    (writePrefix_mono e.draw.written Finset.subset_union_left) (fun M => ?_)
  exact writePrefix_mono (writePrefix_append (e.second M).run_eq
    (writePrefix_mono (e.second M).prefix_writes Finset.subset_union_left)
    (writePrefix_mono (e.ports M).call.paid.stores Finset.subset_union_right))
    Finset.subset_union_right

end Execution

theorem prefixIn (h : Entry a q m) (rows : ReadyRows a q m) :
    PrefixIn text m (ticks a q) (writes (a.draw d r)) := by
  rintro P s rfl live site
  obtain ⟨_,_,_,_,e⟩ := execute h rows live site
  exact e.written

#print axioms start
#print axioms execute
#print axioms Execution.post
#print axioms Execution.physical
#print axioms prefixIn
end CVPRelease.TreeHead
