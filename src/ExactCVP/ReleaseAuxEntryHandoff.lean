import ExactCVP.ReleaseAuxEntryReader

/-! # Memory-only handoff and the observable mark length -/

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

variable {m n k : ℕ} {j : Job m n} {ok : Valid j} {v u : Memory}
  {s z : State} {P : Program}

/-- Everything needed at the return point, without a scratch-register
precondition or a reference to a canonical cache. -/
structure Handoff (ok : Valid j) (v : Memory) : Prop where
  sources : Sources j v
  record : Record j v
  args : ForestArgs.Input j.args v
  resident : Resident j v
  weights : WeightsAt ok v
  chart : Chart ok v
  meaning : Meaning ok v

theorem Execution.handoff (e : Execution ok P s z k) : Handoff ok z.mem :=
  ⟨e.keep.sources,e.keep.record,e.data.2,e.data.1,e.weights,e.physical,e.meaning⟩

theorem Execution.runs (e : Execution ok P s z k) :
    ∃ W, Runs W text s.mem (ticks j k) (writes ok)
      (fun v => v = z.mem ∧ Handoff ok v) := by
  obtain ⟨w,h⟩ := e.paid
  exact ⟨w,h.toReturn.runs le_rfl ⟨rfl,e.handoff⟩⟩

/-- The word before the chart contains the total precisely on the
nonempty arm. This lemma uses no volatile pointer from the builder. -/
theorem WeightsAt.last (h : WeightsAt ok v) (ne : 0 < j.xs.length) :
    v ((plan ok).F-1) = (j.mass:ℤ) ∧ 0 < j.mass := by
  have pos : 0 < j.rows.length := by rw [j.rows_length];exact ne
  let i : Fin j.rows.length := ⟨j.rows.length-1,by omega⟩
  have last : Weights.cumulative j.weight i = j.mass := by
    rw [Weights.cumulative_eq_sum,Job.mass,Weights.Pure.total_eq,Weights.total_eq_sum]
    exact Finset.sum_congr rfl fun r _ => ite_eq_left (show r ≤ i by
      change r.val ≤ j.rows.length-1;omega)
  have addr : (plan ok).F-1 = (v 151).toNat+i.val := by
    rw [← h.limit,h.count,Int.toNat_natCast,← j.rows_length]
    change _ = _ + (j.rows.length-1)
    omega
  have valid : 0 < j.variance := ForestCost.variance_pos ok.ctx.positive n j.cur.result.index
  rw [addr,(h.cells i).2,last]
  exact ⟨rfl,(j.request pos).base.leaf.positive valid⟩

/-- Decode the length needed by the next worker. In the zero case
there is no read at chartBase - 1. -/
def markBits (v : ℕ → ℤ) :=
  if v 150 = 0 then 0 else
    (Nat.pow (v 154).toNat 3+2)*Nat.clog 2 (v ((v 155).toNat-1)).toNat + (v 156).toNat*(v 158).toNat

namespace Handoff
variable (h : Handoff ok v)
include h

theorem mark_length : markBits v = j.marks.bits := by
  simp only [markBits,h.weights.count,Int.natCast_eq_zero,j.mark_bits]
  by_cases emp : j.xs.length = 0
  · rw [ite_eq_left emp,ite_eq_left emp]
  · have total := h.weights.last (Nat.pos_of_ne_zero emp)
    rw [ite_eq_right emp,ite_eq_right emp,h.weights.original,h.chart.base,h.weights.cut,
      h.chart.stride,Int.toNat_natCast,Int.toNat_natCast,total.1,Int.toNat_natCast,
      Int.toNat_natCast,Int.toNat_natCast]
    rfl

theorem bank :
    WordsAt v 140 [n,j.cur.cols,0,j.cur.cols,j.cur.result.index,6,j.afterCache,1] ∧
    WordsAt v 150 [j.xs.length,(ports ok).sums,(ports ok).table,j.cur.cols,n,
      (plan ok).F,j.cur.cut,(plan ok).pairs,j.stride] ∧
    WordsAt v 180 [j.packedBase,j.den,LayerCache.matrix j.free m n,
      LayerCache.target j.free m n j.cur.start,j.cacheBase,j.afterCache,j.cur.cols] := by
  have a := h.args
  have w := h.weights
  have c := h.chart
  have r := h.resident.ports
  simp only [wordsAt_cons,wordsAt_nil,and_true]
  exact ⟨⟨a.rank,a.current,a.depth,a.exponent,a.index,a.confidence,a.pointer,a.mode⟩,
    ⟨w.count,w.sumsPtr,w.rowsPtr,w.rank,w.original,c.base,w.cut,c.pairs,c.stride⟩,
    ⟨r.cols,r.den,r.mat,r.vec,r.dest,r.cursor,r.rank⟩⟩

theorem returned_cache :
    GramRAM.Packed v (v 180).toNat j.cols j.rhs ∧
    CacheRAM.Materialized (v 184).toNat (cache (v 181) j.cols j.rhs) v ∧
    WordsAt v (v 184).toNat (CacheRAM.words j.current) ∧
    (v 185).toNat = (v 184).toNat + CacheRAM.cells (v 186).toNat ∧
    (v 185).toNat ≤ (v 152).toNat := by
  have p := h.resident.ports
  simp only [p.cols,p.dest,p.den,p.cursor,p.rank,h.weights.rowsPtr,Int.toNat_natCast]
  exact ⟨h.resident.packed,h.resident.cells,h.resident.cells.flat,rfl,(weight_limits ok).2.2⟩

theorem empty (emp : j.xs.length = 0) :
    v 150 = 0 ∧ v 151 = (j.afterCache:ℤ) ∧ v 152 = (j.afterCache:ℤ) ∧
    v 155 = (j.afterCache:ℤ) ∧ v 158 = (j.stride:ℤ) ∧ 0 < v 158 ∧
    j.weightWords = [] ∧ j.sums = [] ∧ markBits v = 0 ∧
    (v 113).toNat = j.afterCache + j.cur.cut*j.cur.cols + 4*j.cur.cut := by
  have zero := j.rows_length.trans emp
  have arr : (ports ok).table = j.afterCache := by
    change WeightFrame.records j.afterCache m j.rank j.cur.cut j.rows.length = _
    rw [WeightFrame.records,ite_eq_left zero]
  obtain ⟨limit,shape,_⟩ := weight_limits ok
  rw [zero,Nat.zero_mul,Nat.mul_zero,arr] at shape
  rw [zero] at limit
  have sums : (ports ok).sums = j.afterCache := by omega
  have first : (plan ok).F = j.afterCache := by omega
  have base := h.chart.base.trans (congrArg Nat.cast first)
  have count : v 150 = 0 := by rw [h.weights.count,emp,Nat.cast_zero]
  exact ⟨count,h.weights.sumsPtr.trans (congrArg Nat.cast sums),
    h.weights.rowsPtr.trans (congrArg Nat.cast arr),base,h.chart.stride,
    by rw [h.chart.stride];exact Int.natCast_pos.mpr h.chart.positive,
    List.eq_nil_of_length_eq_zero (j.lengths.1.trans emp),
    List.eq_nil_of_length_eq_zero (j.lengths.2.trans emp),
    by rw [markBits,ite_eq_left count],by rw [h.chart.layout.2.2,base,Int.toNat_natCast]⟩

theorem compatible (ne : 0 < j.rows.length) :
    ChartPack.Compatible (plan ok) j.den j.cols j.rhs (j.request ne) :=
  ⟨by rw [← h.resident.ports.den];exact h.meaning.scores.castRep,
    h.meaning.scores.independent,rfl,rfl,plan_value ok⟩

end Handoff

#print axioms markBits
#print axioms Execution.runs
#print axioms WeightsAt.last
#print axioms Handoff.mark_length
#print axioms Handoff.bank
#print axioms Handoff.returned_cache
#print axioms Handoff.empty

end CVPRelease.AuxEntry
