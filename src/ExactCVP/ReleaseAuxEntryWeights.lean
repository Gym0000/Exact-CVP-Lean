import ExactCVP.ReleaseAuxEntryRun

/-! # Child rows, individual weights and inclusive sums at the final PC -/

namespace CVPRelease.AuxEntry

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open GramRebase (Represents cache scale)
open Spec (Basis Coeff)
open PickScan (Fraction)
open ForestArgs (Args emitArgs)
open FlagImage (Local)
open Spine (Frame)
open RationalChart (projectOff)
open CVPBase (gsLengthSq)

variable {m n k : ℕ} {j : Job m n} {ok : Valid j} {v : Memory}
  {s a z : State} {P : Program}

namespace Job
variable (j : Job m n)

/-- The current level sets the reader variance. The parent sets only the
eventual selection margin. -/
def variance := Pick.qSq j.cur.variance n j.cur.result.index
def level := j.args.j+1

def request (ne : 0 < j.rows.length) : EndLeaf.Request 0 (j.cur.cols-0) m j.cur.cut :=
  TreeHead.reader j.basis j.cut_le j.point j.cur.variance n j.cur.result.index j.args.j j.rows ne

/-- The index supplies nonemptiness for precisely the table being read.
This definition also gives the unique empty family when there are no rows. -/
def weight (i : Fin j.rows.length) : ℕ :=
  Suffix.lookup (ReverseRAM.seriesTable (d:=0) (r:=j.cur.cols-0) (k:=j.cur.cut)
    j.basis j.point j.rows (Nat.zero_lt_of_lt i.isLt) j.variance n) i

def weightWords := vw fun i => (j.weight i : ℤ)
def sums := vw fun i => (Weights.cumulative j.weight i : ℤ)

theorem lookup (ne : 0 < j.rows.length) :
    j.weight = Suffix.lookup (j.request ne).base.leaf.tab := rfl

theorem cumulative (ne : 0 < j.rows.length) : j.sums = LeafPorts.cumulative (j.request ne) := rfl

theorem lengths : j.weightWords.length = j.xs.length ∧ j.sums.length = j.xs.length := by
  simp only [weightWords,sums,vw,List.length_ofFn,j.rows_length,and_self]

end Job

/-- Only physical addresses from the persistent descriptor are used.
Exactly N weight words immediately precede the N inclusive sums. -/
structure WeightsAt (ok : Valid j) (v : Memory) : Prop where
  count : v 150 = (j.xs.length:ℤ)
  sumsPtr : v 151 = ((ports ok).sums:ℤ)
  rowsPtr : v 152 = ((ports ok).table:ℤ)
  rank : v 153 = (j.cur.cols:ℤ)
  original : v 154 = (n:ℤ)
  cut : v 156 = (j.cur.cut:ℤ)
  children : WordsAt v (v 152).toNat (j.xs.flatMap vw)
  individual : WordsAt v ((v 151).toNat-(v 150).toNat) j.weightWords
  cumulative : WordsAt v (v 151).toNat j.sums
  limit : (v 151).toNat + (v 150).toNat = (plan ok).F

theorem weight_ports (h : Finished ok a z) :
    z.mem 150 = (j.rows.length:ℤ) ∧ z.mem 151 = ((ports ok).sums:ℤ) ∧
    z.mem 152 = ((ports ok).table:ℤ) ∧ z.mem 153 = (j.rank:ℤ) ∧
    z.mem 154 = (n:ℤ) ∧ z.mem 156 = (j.cur.cut:ℤ) := by
  obtain ⟨_,store,kept,_⟩ := h.source
  have r := store.result.ports
  refine ⟨h.keep.2.2,?_,?_,?_,?_,?_⟩
  all_goals rw [kept _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  exacts [r.cumulative,r.table,r.rank,r.original,r.cut]

theorem weight_limits (ok : Valid j) :
    (ports ok).sums + j.rows.length = (plan ok).F ∧
    (ports ok).table + j.rows.length*(j.rank-j.cur.cut) + 4*j.rows.length = (ports ok).sums ∧
    j.afterCache ≤ (ports ok).table := by
  have h := (WeightFrame.capacity j.afterCache m j.rank j.cur.cut j.rows.length).2.2
  exact ⟨h.1,h.2,LayerTables.earlier ..⟩

theorem reader (h : Finished ok a z) (ne : 0 < j.rows.length) :
    let q := j.request ne
    TreeHead.Durable (FreshForest.args (ForestLoop.Batch.fromArgs j.args) (ports ok)
      (plan ok).next 0 0) q z.mem ∧
    WordsAt z.mem (ports ok).sums (LeafPorts.cumulative q) ∧
    WordsAt z.mem (ports ok).table (j.rows.flatMap vw) ∧
    WordsAt z.mem (ports ok).qs q.base.leaf.problem.widths ∧
    ChartPack.Compatible (plan ok) j.den j.cols j.rhs q :=
  h.reader ok.projected.1 ok.projected.2 ok.ctx.positive ok.value ne

/-- The volatile weight pointer in 222 need not survive ChartPack.
Its old value is reconstructed from the preserved sum pointer and count. -/
theorem individual (h : Finished ok a z) :
    WordsAt z.mem ((ports ok).sums - j.rows.length) j.weightWords := by
  apply CenterRAM.coord_fields.mpr
  intro i
  have ne := Nat.zero_lt_of_lt i.isLt
  obtain ⟨w,stored,_,prior⟩ := h.source
  have r := WeightFrame.Result.reader (q:=j.request ne) stored.result
    ok.projected.1 ok.projected.2 ok.ctx.positive rfl
  have written := (CenterRAM.coord_fields.mp r.arrays.weights) i
  have pointer := r.output.physical.pointers.2.2.1
  have loc : (w.mem 222).toNat = (ports ok).sums - j.rows.length := by
    rw [pointer,Int.toNat_natCast]
    change _ = WeightFrame.sumBase j.afterCache m j.rank j.cur.cut j.rows.length - j.rows.length
    rw [WeightFrame.sumBase,ite_eq_right ne.ne',WeightJoin.sums,Nat.add_sub_cancel]
    rfl
  rw [loc] at written
  obtain ⟨stop,shape,start⟩ := weight_limits ok
  have high := ok.layout.front.trans j.extent
  exact (prior _ (by omega) (show _ < (plan ok).F by omega)).trans written

theorem weights (h : Finished ok a z) : WeightsAt ok z.mem := by
  obtain ⟨count,sums,rows,rank,orig,cut⟩ := weight_ports h
  refine ⟨count.trans (congrArg Nat.cast j.rows_length),sums,rows,
    rank.trans (congrArg Nat.cast j.rank_eq.symm),orig,cut,?_,?_,?_,?_⟩
  · rw [rows,Int.toNat_natCast,← j.row_words]
    by_cases ne : 0 < j.rows.length
    · exact (reader h ne).2.2.1
    · rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos ne)]
      exact wordsAt_nil _ _
  · rw [sums,count,Int.toNat_natCast,Int.toNat_natCast]
    exact individual h
  · rw [sums,Int.toNat_natCast]
    by_cases ne : 0 < j.rows.length
    · exact (reader h ne).2.1
    · apply CenterRAM.coord_fields.mpr
      intro i
      exact (ne (Nat.zero_lt_of_lt i.isLt)).elim
  · rw [sums,count,Int.toNat_natCast,Int.toNat_natCast]
    exact (weight_limits ok).1

theorem Execution.weights (e : Execution ok P s z k) : WeightsAt ok z.mem := by
  obtain ⟨_,_,h⟩ := e.finished
  exact AuxEntry.weights h

theorem WeightsAt.cells (h : WeightsAt ok v) (i : Fin j.rows.length) :
    v ((v 151).toNat-(v 150).toNat+i.val) = (j.weight i:ℤ) ∧
    v ((v 151).toNat+i.val) = (Weights.cumulative j.weight i:ℤ) :=
  ⟨CenterRAM.coord_fields.mp h.individual i,CenterRAM.coord_fields.mp h.cumulative i⟩

#print axioms Job.weight
#print axioms reader
#print axioms individual
#print axioms Execution.weights

end CVPRelease.AuxEntry
