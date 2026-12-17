import ExactCVP.ReleaseTreeEdgePrefix

/-! # Persistent sources and unused allocation on the joined path -/

namespace CVPRelease.TreeEdge

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPRelease.Flow (Segment Exit)
open LeafBatch (Job Row Route)
open FlagImage (Stage)
open CVP.IntegerAveraging (Vec)

variable {d r D c : ℕ} {J : Job d r D c} {P : Program} {s z : State}

variable {a : Args} {y : Exit (Sample (15*d+r))} {ν : PMF (Exit (Sample (15*d+r)))}

/-- The original cumulative counts, records, chart data and signed
shear are available even for layouts that put some of them above the
temporary vector. -/
theorem Branch.sources (p : Branch J a P s y) (b : J.Layout) :
    LeafBatch.Sources J y.state.mem := by
  cases p with
  | @done x v out final dur hist _ l _ call t =>
    have res := (hist.result b).ready.input
    have same {i : ℕ} (hi : 256 < i) (lo : i < J.dst) :
        (final t).mem i = x.state.mem i :=
      (call.preserve t hi (.inl (lo.trans_le (show J.dst ≤ J.stop from Nat.le_add_right ..)))).trans
        (l.paid.frame i (by rw [mem_regs]; omega))
    have arr {i n : ℕ} {xs : List ℤ} (hi : 256 < i) (lo : i+n ≤ J.dst)
        (len : xs.length = n) (w : WordsAt x.state.mem i xs) : WordsAt (final t).mem i xs :=
      fun j => (same (by omega) (by omega)).trans (w j)
    have r := b.first.reader
    refine ⟨?_,arr r.tableHigh b.records (PickRow.flat_length _) res.arrays.records,
      arr r.rowsHigh b.rows J.q.base.leaf.problem.rows_length res.arrays.rows,
      arr r.qsHigh b.pairs J.q.base.leaf.problem.widths_length res.arrays.pairs,
      arr b.first.matrixHigh b.matrix (ShearRAM.matrix_length _) res.matrix⟩
    intro j
    have lo := b.sums
    have lt : j.val < J.q.xs.length := j.isLt
    exact (same (r.sumsHigh.trans_le (Nat.le_add_right ..)) (by omega)).trans (res.arrays.sums j)

/-- Slots in the two reserved output columns after the live records. -/
def Unused (n : ℕ) (v : Memory) (q : ℕ) : Prop :=
  ((v 110).toNat + (v 212).toNat*n ≤ q ∧ q < (v 111).toNat) ∨
  ((v 111).toNat + (v 212).toNat ≤ q ∧ q < (v 115).toNat)

private theorem peel_unused {src : LayerInit.Source} {B q : ℕ} {m : Memory}
    (high : 256 < src.p) (o : PeelRAM.Output src B m) (off : Unused src.n m q) :
    src.p ≤ q ∧ q ∉ PeelRAM.writes src B := by
  let buf := (PeelRAM.bottom src).top B
  have order : (PeelRAM.bottom src).p ≤ buf.hits ∧ buf.hits+3*B ≤ buf.newX :=
    ⟨PeelRAM.hits_ge ..,Nat.le_add_right ..⟩
  have first : src.p ≤ (PeelRAM.bottom src).p := PeelRAM.descend_ptr ..
  have next : buf.newR = buf.newX + B*src.n := by rw [← PeelRAM.bottom_dim src]; rfl
  simp only [Unused,o.base,o.count,o.pathBase,o.free,Int.toNat_natCast] at off
  change (buf.newX+(PeelRAM.answer src B).length*src.n ≤ q ∧ q < buf.newR) ∨
    (buf.newR+(PeelRAM.answer src B).length ≤ q ∧ q < buf.newR+B) at off
  have x : buf.newX ≤ q := by omega
  refine ⟨by omega,?_⟩
  intro hit
  have active : PeelRAM.Active buf src.n (PeelRAM.answer src B).length q :=
    PeelRAM.root_active (by omega) (by change buf.hits ≤ q; omega) hit
  have bound := PeelRAM.answer_le src B
  have := Nat.mul_le_mul_right src.n bound
  unfold PeelRAM.Active at active
  omega

/-- Unused record and route slots still contain the caller's old words.
The peel's temporary and triple arrays are disjoint from these slots. -/
theorem Branch.unused (p : Branch J a P s y) (b : J.Layout) {q : ℕ}
    (off : Unused (15*d+r) y.state.mem q) : y.state.mem q = s.mem q := by
  cases p with
  | @done x v out final dur hist _ l _ call t =>
    let u := batch J a x.value
    have peel := (call.peel t).path
    have hi : 256 < u.free := (show 256 < 258 by decide).trans_le (call.handoff t).high
    obtain ⟨lo,away⟩ := peel_unused (src := u.source t) hi peel.returned.value off
    change u.free ≤ q at lo
    have high := hi.trans_le lo
    have start : J.stop ≤ u.free := by
      change u.p ≤ u.free
      unfold RouteBatch.Batch.free RouteBatch.Batch.marks RouteBatch.Batch.paths
      omega
    have before : q ∉ LeafBatch.area J 0 J.k := by
      have post := start.trans lo
      have := b.tmp
      have := b.tape
      unfold Job.stop Job.ptr at post
      simp only [LeafBatch.area,Finset.mem_union,mem_rg,J.ptr_zero]
      omega
    exact (peel.exactPath.frame q away).trans
      ((RouteBatch.high_frame (call.toPhysical.frame t) high (.inr lo)).trans
        ((l.paid.frame q (by rw [mem_regs]; omega)).trans ((hist.result b).frame q before)))

#print axioms Branch.sources
#print axioms Branch.unused
end CVPRelease.TreeEdge
