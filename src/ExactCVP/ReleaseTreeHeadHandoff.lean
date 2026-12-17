import ExactCVP.ReleaseTreeHeadPacked

/-! # Uniform support interface for both implementations -/

namespace CVPRelease.TreeHead

open LinftySVP.Algorithm (Memory State Program bits run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber
open EndLeaf (Request)

open LinftySVP.Algorithm (space)
open CVP.IntegerAveraging (Vec)
variable {d r D c : ℕ} {a : Args} {q : Request d r D c} {M : Maps (15*d) r}
    {m u v : Memory} {P : Program} {s t z : State}
variable {w y : State} {j : ℕ} {out mid before ports ret : Maps (15*d) r → State}
    {lengths : Maps (15*d) r → ℕ}

variable {B : LeafPorts.Bases} {cost n start : ℕ} {E : Finset ℕ}

/-- A concrete reader can be supplied without any matrix argument.
The key in the template is erased before the call. -/
def reader (A : Spec.Basis D (15*d+r)) (cut : c ≤ 15*d+r) (t : Fin D → ℚ)
    (Q : ℚ) (orig i j : ℕ) (xs : List (Fin (15*d+r-c) → ℤ)) (pos : 0 < xs.length) :
    Request d r D c :=
  ⟨A,cut,t,Q,orig,i,j+1,xs,pos,zeroMap d r⟩

theorem keyed_replace (q : Request d r D c) (N M : Maps (15*d) r) :
    keyed (keyed q N) M = keyed q M := rfl

theorem Entry.replace (h : Entry a q m) (M : Maps (15*d) r) : Entry a (keyed q M) m := by
  obtain ⟨head,regs,fit,valid,sums,records,pairs⟩ := h
  refine ⟨head,?_,?_,?_,sums,records,?_⟩
  · exact ⟨regs.children,regs.sums,regs.table,regs.rank,regs.orig,regs.rows,regs.cut,
      regs.pairs,regs.stride⟩
  · exact ⟨fit.high,fit.sumsHigh,fit.tableHigh,fit.rowsHigh,fit.qsHigh,
      fit.sums,fit.records,fit.rows,fit.pairs⟩
  · exact ⟨valid.level,valid.full,valid.positive,valid.original⟩
  · rw [pairs_eq]
    exact pairs

theorem Cached.Chart.replace (h : Cached.Chart a q m) (M : Maps (15*d) r) :
    Cached.Chart a (keyed q M) m := ⟨h.high,h.room,h.lines,h.targets⟩

/-- Immediately after the save, 163 can still contain arbitrary junk.
At the handoff, all eight positions from 160 to 167 are meaningful. -/
theorem Kept.bank (h : Kept a q M m u) :
    WordsAt u 160 [d,r,a.j,(a.draw d r).raw,a.cap,a.used,a.concat,a.remaining] ∧
    (∀ i, 150 ≤ i → i ≤ 159 → u i = m i) ∧
    u 163 = u 105 ∧ u 113 = ((a.draw d r).next : ℤ) ∧
    u 118 = ((a.draw d r).square : ℤ) := by
  simp only [wordsAt_cons,wordsAt_nil,and_true]
  have x := h.saved
  exact ⟨⟨x.dim,x.cols,x.level,h.rawPtr,x.cap,x.used,x.concat,x.remaining⟩,
    h.persistent,h.rawPtr.trans h.resident.pointers.matrix.symm,
    h.resident.pointers.free,h.resident.pointers.shear⟩

/-- Raw row-major copy directly via the routing register. -/
theorem Kept.raw (h : Kept a q M m u) (i : Fin (15*d)) (j : Fin r) :
    u ((u 163).toNat+i.val*r+j.val) = ((M i j).val : ℤ) := by
  rw [h.rawPtr,Int.toNat_natCast]
  exact h.resident.raw i j

theorem Kept.concat (h : Kept a q M m u) {x : ForestArgs.Args} {old : Memory}
    {xs : List (Vec x.l)} {left : ℕ} (prior : ForestArgs.Concat x old xs left m)
    (head : Header a d r m) (hi : 256 < x.f) (fit : x.frontier ≤ a.p) :
    u 165 = (xs.length : ℤ) ∧ u 166 = x.f ∧ u 167 = left ∧
    WordsAt u x.f (ForestArgs.rowWords xs) ∧ ForestArgs.Prior x old u := by
  have len : xs.length ≤ x.slots := (Nat.le_add_right ..).trans prior.room
  have room : x.f + xs.length*x.l ≤ a.p :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) x.f).trans fit
  exact ⟨h.saved.used.trans (head.used.symm.trans prior.used),
    h.saved.concat.trans (head.concat.symm.trans prior.base),
    h.saved.remaining.trans (head.remaining.symm.trans prior.remaining),
    h.earlier.words hi room (ForestArgs.rowWords_length _) prior.rows,
    fun i lo up => (h.earlier i lo (up.trans_le (x.front_le.trans fit))).trans
      (prior.prior i lo up)⟩

/-- The postcondition includes the identical physical LeafPorts exit,
its library run, the real producer job and the frame of the complete image.
Here start is the absolute entry of the 35-instruction setup. -/
structure Delivery (a : Args) (q : Request d r D c) (B : LeafPorts.Bases)
    (start cost : ℕ) (E : Finset ℕ) (P : Program) (s : State)
    (M : Maps (15*d) r) (z : State) : Prop extends Kept a q M s.mem z.mem where
  pc : z.pc = start+35
  live : z.halted = false
  valid : (LeafPorts.job (keyed q M) B a.k start).Valid
  input : (LeafPorts.job (keyed q M) B a.k start).Input z.mem
  ports : LeafPorts.Input (keyed q M) B a.k z.mem
  prepared : ∃ y, y.pc = start ∧ LeafPorts.Execution (keyed q M) B a.k P y z ∧
    Runs ((LeafPorts.params (keyed q M) B a.k).W (LeafPorts.mass q)) LeafPorts.text y.mem
      (LeafPorts.ticks (LeafPorts.mass q)) LeafPorts.writes
      (fun u => u = z.mem ∧ LeafPorts.Input (keyed q M) B a.k u ∧
        (LeafPorts.params (keyed q M) B a.k).Output (LeafPorts.mass q) u ∧
        (LeafPorts.job (keyed q M) B a.k start).Input u)
  frame : SameOutside E s.mem z.mem
  time : z.time ≤ s.time + cost
  peak : max z.peak (space z.mem) ≤ TapeRAM.baseline s + 2*cost

theorem deliver (K : Kept a q M s.mem z.mem) (ok : Valid a q)
    (pc : y.pc = start) (e : LeafPorts.Execution (keyed q M) B a.k P y z)
    (frame : SameOutside E s.mem z.mem) (pay : z.time ≤ s.time + cost)
    (path : z ∈ (run P n s).support) : Delivery a q B start cost E P s M z := by
  have f := e.call.paid
  have ready := e.ready
  rw [pc] at ready
  have valid := e.layout.valid ok.full ok.positive ok.original a.k start
  have input := e.input.frame e.layout f.frame
  refine ⟨K,e.call.exit_pc.trans (congrArg (· + 35) pc),f.live,valid,ready,input,
    ⟨y,pc,e,z.mem,_,f.steps,le_rfl,⟨rfl,input,e.call.out,ready⟩,f.frame,f.written⟩,
    frame,pay,?_⟩
  have := TapeRAM.run_growth path
  change TapeRAM.baseline z ≤ _
  omega

theorem Delivery.ports_read (h : Delivery a q B start cost E P s M z) :
    z.mem 100 = (a.k : ℤ) ∧ z.mem 218 = (B.mat : ℤ) ∧
    z.mem 219 = ((B.free+q.reader.count+(15*d+r) : ℕ) : ℤ) ∧
    TapeRAM.Args z.mem B.free q.reader.count ∧
    PickRow.Arrays (keyed q M).base.leaf (LeafPorts.bases (keyed q M) B) z.mem ∧
    (LeafPorts.job (keyed q M) B a.k start).pc = z.pc ∧
    (LeafPorts.job (keyed q M) B a.k start).stop =
      B.free + q.reader.count + (15*d+r) + a.k*(15*d+r) :=
  ⟨h.input.count,h.input.leaf.matPtr,h.input.leaf.destPtr,h.input.leaf.draw,
    h.input.leaf.arrays,h.pc.symm,rfl⟩

def outcome (a : Args) (q : Request d r D c) (P : Program) (s : State) :=
  Delivery a q (a.bases d r) (s.pc+130) (polynomial a q s.pc)
    (writes (a.draw d r)) P s

theorem Execution.delivery (e : Execution a q P s t out mid ret) (M : Maps (15*d) r) :
    outcome a q P s M (ret M) := by
  have path : ret M ∈ (run P (ticks a q) s).support := by
    rw [e.physical]
    exact (PMF.mem_support_map_iff ..).mpr ⟨M,MatrixDraw.law_mem M,rfl⟩
  exact deliver (e.post M).toKept e.entry.valid (e.pcWire M) (e.ports M)
    (e.written.frame _ le_rfl _ path)
    ((e.time M).trans (Nat.add_le_add_left (polynomial_bound ..) _)) path

namespace Cached

def outcome (a : Args) (q : Request d r D c) (P : Program) (s : State) :=
  Delivery a q (bases a d r c) (s.pc+273) (polynomial a q s.pc) (writes a d r c) P s

theorem Execution.delivery (e : Execution a q P s t out mid before ports ret lengths)
    (M : Maps (15*d) r) : outcome a q P s M (ret M) := by
  have path : ret M ∈ (run P (ticks a q (lengths M)) s).support :=
    e.segment.physical ⟨M,ret M,ticks a q (lengths M)⟩
      ((PMF.mem_support_map_iff ..).mpr ⟨M,MatrixDraw.law_mem M,rfl⟩)
  exact deliver (e.post M).toKept e.entry.valid (e.pcPorts M) (e.leaf M)
    (e.frame M) ((e.time M).trans (Nat.add_le_add_left (polynomial_bound ..) _)) path

end Cached

#print axioms Kept.concat
#print axioms Delivery.ports_read
#print axioms Execution.delivery
#print axioms Cached.Execution.delivery
end CVPRelease.TreeHead
