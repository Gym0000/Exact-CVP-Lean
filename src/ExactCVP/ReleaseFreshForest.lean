import ExactCVP.ReleaseForestRun
import ExactCVP.ReleaseTreeHead

/-! # Reopening the same nonempty child on every independent matrix draw -/
namespace CVPRelease.FreshForest
open LinftySVP.Algorithm (Memory State Program)
open ForestLoop (Batch cursor Turn Ready Frame)
open TreeHead (Args Durable Fit Valid Entry keyed)
open EndLeaf (Request)
open CVP.BinaryFiber (Maps)
open RSA.RAM.Lib (WordsAt)
open FlagImage (Stage)

structure Ports where
  sums : ℕ
  table : ℕ
  rows : ℕ
  qs : ℕ

def args (t : Batch) (b : Ports) (f used left : ℕ) : Args :=
  ⟨t.j,t.k,f,t.cap,used,t.base,left,b.sums,b.table,b.rows,b.qs⟩

variable {D c : ℕ}

def Chart (mode : Bool) (t : Batch) (b : Ports) (q : Request t.d t.r D c)
    (f : ℕ) (u : Memory) : Prop :=
  if mode then TreeHead.Cached.Chart (args t b f 0 0) q u
  else b.rows + c*(2+2*t.n) ≤ f ∧ WordsAt u b.rows q.base.leaf.problem.rows ∧
    (c = 0 ∨ t.d = 0 ∨ t.r = 0)

/-- The chart mode is a link-time choice. The original-rank call
materializes its sheared rational rows after each draw. A zero-shear
auxiliary rank can instead share its actual rational rows. -/
structure Shared (mode : Bool) (t : Batch) (b : Ports) (q : Request t.d t.r D c)
    (u : Memory) : Prop where
  valid : Valid (args t b t.base 0 0) q
  fit : Fit (args t b t.base 0 0) q
  regs : Durable (args t b t.base 0 0) q u
  sums : WordsAt u b.sums (LeafPorts.cumulative q)
  records : WordsAt u b.table (q.xs.flatMap RSA.RAM.Lib.vw)
  pairs : WordsAt u b.qs q.base.leaf.problem.widths
  chart : Chart mode t b q t.base u

variable {t : Batch} {b : Ports} {q : Request t.d t.r D c} {mode : Bool}
    {m : Memory} {s v z : State} {left step : ℕ} {xs : List t.Row}

theorem FrameCopy {p : ℕ} {ws : List ℤ} (r : Ready t m step left xs s)
    (hi : 256 < p) (room : p + ws.length ≤ t.base) (stored : WordsAt m p ws) :
    WordsAt s.mem p ws := by
  intro i
  have := i.isLt
  exact (r.frame.old _ (by omega) (by omega)).trans (stored i)

theorem activate (src : Shared mode t b q m) (r : Ready t m step left xs s) :
    let a := args t b (cursor s) xs.length left
    Entry a q s.mem ∧ Chart mode t b q (cursor s) s.mem := by
  intro a
  have low : t.base ≤ cursor s := (Nat.le_add_right ..).trans r.low
  have fit := src.fit
  have up : Fit a q := ⟨r.positive,fit.sumsHigh,fit.tableHigh,fit.rowsHigh,fit.qsHigh,
    fit.sums.trans low,fit.records.trans low,fit.rows.trans low,fit.pairs.trans low⟩
  have keep := src.regs.keep (u:=s.mem) (fun i hi le => r.frame.fixed i (by omega) (by omega))
  have ports : Durable a q s.mem := ⟨keep.children,keep.sums,keep.table,keep.rank,keep.orig,
    keep.rows,keep.cut,keep.pairs,keep.stride⟩
  have val := src.valid
  have h := r.header
  have ctr := r.control
  refine ⟨⟨⟨⟨h.dim,h.cols,h.level,h.free⟩,h.arrivals,h.limit,ctr.stored,ctr.ptr,ctr.remaining⟩,
    ports,up,⟨val.level,val.full,val.positive,val.original⟩,FrameCopy r fit.sumsHigh ?_ src.sums,
    FrameCopy r fit.tableHigh ?_ src.records,FrameCopy r fit.qsHigh ?_ src.pairs⟩,?_⟩
  · unfold LeafPorts.cumulative
    rw [RSA.RAM.Lib.vw,List.length_ofFn]
    exact fit.sums
  · rw [PickRow.flat_length];exact fit.records
  · rw [q.base.leaf.problem.widths_length];exact fit.pairs
  · have e := src.chart
    unfold Chart at e ⊢
    split at e
    · rename_i yes
      rw [ite_eq_left yes]
      have room : b.rows+c*t.n+c ≤ t.base := e.room
      have rowHi : 256 < b.rows := (by decide : 256 < 257).trans e.high
      refine ⟨e.high,e.room.trans low,FrameCopy r rowHi ?_ e.lines,
        FrameCopy r (rowHi.trans_le (Nat.le_add_right ..)) ?_ e.targets⟩
      · rw [ShearRAM.matrix_length]
        exact Nat.le_of_add_right_le room
      · rw [RSA.RAM.Lib.vw,List.length_ofFn];exact room
    · rename_i no
      rw [ite_eq_right no]
      exact ⟨e.1.trans low,FrameCopy r fit.rowsHigh
        (by rw [q.base.leaf.problem.rows_length];exact e.1) e.2.1,e.2.2⟩

#print axioms args
#print axioms activate
end CVPRelease.FreshForest
