import ExactCVP.ReleaseTreeHeadCacheInput

/-! # The placed chart builder followed by the 35-instruction ports image -/

namespace CVPRelease.TreeHead.Cached

open LinftySVP.Algorithm (Memory State Program bits run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber
open EndLeaf (Request)
open ShearRAM (rowLen batchText batchWrites batchTicks)

variable {d r D c : ℕ} {a : Args} {q : Request d r D c} {M : Maps (15*d) r}
    {m u v : Memory} {P : Program} {s t z : State}
variable {w y : State} {j : ℕ} {out mid before ports ret : Maps (15*d) r → State}
    {lengths : Maps (15*d) r → ℕ}

def rowCost (a : Args) (q : Request d r D c) := batchTicks (15*d+r) (width a q) c

def rowWrites (a : Args) (d r c : ℕ) :=
  batchWrites (a.draw d r).next (15*d+r) c

abbrev Scan (a : Args) (q : Request d r D c) (M : Maps (15*d) r) (w y : State) (j : ℕ) :=
  let n := 15*d+r
  let p := ptr a d r c
  ShearRAM.Execution (window a q) batchText w (rowCost a q)
    (rowWrites a d r c) (65+c*rowLen n)
    (fun u => WordsAt u p.dst (ShearRAM.tableWords (cache q) (Shear.T M q.J) q.hk))
    (fun u => ShearRAM.BatchInput p (cache q) (Shear.T M q.J) q.hk u ∧
      WeighAll.HighFrame w.mem (rg p.dst (c*rowLen n)) u) y j

theorem scan (h : Entry a q m) (chart : Chart a q m) (rd : Prepared a q M m w.mem)
    (live : w.halted = false) : ∃ y j, Scan a q M w y j :=
  by
  have ly : ShearRAM.BatchLayout (window a q) (ptr a d r c) (15*d+r) c :=
    (chart.separated h.fit).batch (width a q)
  have le : ShearRAM.width (15*d+r) (width a q) ≤ (window a q).width := Nat.le_refl _
  obtain ⟨y,j,e⟩ := ShearRAM.batch_execution (s := w) ly le (sizes h.valid M) rd.input live
  exact ⟨y,j,e⟩

theorem scan_runs (e : Scan a q M w y j) :
    Runs (window a q) batchText w.mem (rowCost a q) (rowWrites a d r c)
      (fun u => u = y.mem ∧ WordsAt u (a.draw d r).next
        (LevelReuse.rows (cache q) M q.J q.hk)) := by
  refine ⟨y.mem,j,e.steps,e.count,⟨rfl,?_⟩,e.frame,e.written⟩
  rw [← ShearRAM.table_eq_rows]
  exact e.result

theorem after_scan (h : Entry a q m) (rd : Prepared a q M m w.mem) (e : Scan a q M w y j) :
    Kept a q M m y.mem ∧ LeafPorts.Input (keyed q M) (bases a d r c) a.k y.mem := by
  have b := h.fit
  have hi := b.high.trans (grow a d r)
  have low (i : ℕ) (lo : 103 ≤ i) (up : i ≤ 255) : y.mem i = w.mem i :=
    e.frame i (by rw [rowWrites,batchWrites,ShearRAM.mem_footprint]; omega)
  have K := rd.kept.keep b.high (fun i lo up => low i lo (by omega))
    (fun i lo up => e.frame i (by rw [rowWrites,batchWrites,ShearRAM.mem_footprint]; omega))
  have rows : WordsAt y.mem (a.draw d r).next (keyed q M).base.leaf.problem.rows := by
    rw [← VarianceRAM.Waiting.rows_eq (keyed q M).base.leaf.problem h.valid.full]
    change WordsAt y.mem _ (LevelReuse.rows (cache q) M q.J q.hk)
    rw [← ShearRAM.table_eq_rows]
    exact e.result
  refine ⟨K,?_,h.arrays K.earlier rows K.resident⟩
  · constructor
    all_goals rw [low _ (by decide) (by decide)]
    exact rd.regs.children
    exact rd.regs.sums
    exact rd.regs.table
    exact rd.regs.rank
    exact rd.regs.orig
    exact rd.regs.free
    exact rd.regs.rows
    exact rd.regs.mat
    exact rd.regs.batch
    exact rd.regs.cut
    exact rd.regs.pairs
    exact rd.regs.stride

structure Execution (a : Args) (q : Request d r D c) (P : Program) (s t : State)
    (out mid before ports ret : Maps (15*d) r → State) (lengths : Maps (15*d) r → ℕ) : Prop
    extends Wired a q P s t out mid where
  chart : Chart a q s.mem
  setup : ∀ M, SetupRun a d r c P (mid M) (before M)
  prepared : ∀ M, Prepared a q M s.mem (before M).mem
  placed : ∀ M, At P (before M).pc (fragment ctl (lowered batchText) (before M).pc)
  scan : ∀ M, Scan a q M (before M) (ports M) (lengths M)
  leaf : ∀ M, LeafPorts.Execution (keyed q M) (bases a d r c) a.k P (ports M) (ret M)

theorem execute (h : Entry a q s.mem) (data : Chart a q s.mem)
    (live : s.halted = false) (site : At P s.pc (image s.pc)) :
    ∃ t out mid before ports ret lengths, Execution a q P s t out mid before ports ret lengths := by
  obtain ⟨f,g,l,n,o,p⟩ := placement site
  obtain ⟨t,out,st⟩ := start h live f g
  obtain ⟨mid,wd⟩ := st.connect l
  have ready (M : Maps (15*d) r) := prepare h data (wd.result M).1 (wd.result M).2
    (wd.second M).live (P := P) (by rw [wd.pcWire]; exact n)
  choose before runs using ready
  have pc (M) : (before M).pc = s.pc+142 := by rw [(runs M).1.next,wd.pcWire]
  choose ports lengths steps using fun M => scan h data (runs M).2 (runs M).1.live
  have each (M) := LeafPorts.placed (q := keyed q M) h.valid.positive (layout h.fit M)
    (after_scan h (runs M).2 (steps M)).2 (steps M).live (P := P)
    (by rw [(steps M).pc,pc,ShearRAM.batch_size]; exact p)
  choose ret leaf using each
  exact ⟨t,out,mid,before,ports,ret,lengths,wd,data,fun M => (runs M).1,
    fun M => (runs M).2,fun M => by rw [pc]; exact o,steps,leaf⟩

structure Post (a : Args) (q : Request d r D c) (s : State) (M : Maps (15*d) r)
    (z : State) : Prop extends Kept a q M s.mem z.mem where
  pc : z.pc = s.pc+308
  live : z.halted = false
  valid : (batch a q M s.pc).Valid
  input : (batch a q M s.pc).Input z.mem
  ports : LeafPorts.Input (keyed q M) (bases a d r c) a.k z.mem
  output : (LeafPorts.params (keyed q M) (bases a d r c) a.k).Output (LeafPorts.mass q) z.mem

namespace Execution
variable (e : Execution a q P s t out mid before ports ret lengths)
include e

theorem pcSetup (M : Maps (15*d) r) : (before M).pc = s.pc+142 := by
  rw [(e.setup M).next,e.pcWire]

theorem pcPorts (M : Maps (15*d) r) : (ports M).pc = s.pc+273 := by
  rw [(e.scan M).pc,e.pcSetup,ShearRAM.batch_size]

theorem post (M : Maps (15*d) r) : Post a q s M (ret M) := by
  have x := e.leaf M
  have f := x.call.paid.frame
  have good := e.entry.valid
  have K := (after_scan e.entry (e.prepared M) (e.scan M)).1.keep e.entry.fit.high
    (fun i lo hi => f i (by rw [LeafPorts.mem_writes]; omega))
    (fun i hi _ => f i (LeafPorts.high_out hi))
  have ready := x.ready
  rw [e.pcPorts] at ready
  exact ⟨K,by rw [x.call.exit_pc,e.pcPorts],x.call.paid.live,
    x.layout.valid good.full good.positive good.original _ _,ready,x.input.frame x.layout f,
    x.call.out⟩

end Execution

#print axioms scan_runs
#print axioms after_scan
#print axioms execute
#print axioms Execution.post
end CVPRelease.TreeHead.Cached
