import ExactCVP.ReleaseAuxEntryMeaning

/-! # The typed mark reader of the exact unsplit emission

This is a pure identification of the data passed to the next worker.
There is no sampling step in the code image.
-/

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

open SpineLaw (Rows reindex erase read)
variable {m n k : ℕ} {j : Job m n} {ok : Valid j} {v : Memory}
  {s z : State} {P : Program}

namespace Job
variable (j : Job m n)

def series := SeriesRows.prepare (d:=0) (m:=j.cur.cols-0) j.basis j.cut_le
  j.point j.cur.variance n j.cur.result.index j.level j.rows

def marks := SpineLaw.marks (Projector.image j.A j.cur.start) j.point
  j.cur.variance n j.cur.result (erase j.xs)

def mass := Weights.Pure.total j.weight

/-- This transport works for every factory, and in particular for the
rank erasure in AuxReader. It changes no bit position or coefficient. -/
private theorem transport {l r : ℕ} (e : r = l) (f : AuxReader.Factory m r)
    (B : Basis m l) (c : ℕ) (h : c ≤ l) (t : Fin m → ℚ) (Q : ℚ) (n i J : ℕ)
    (xs : Rows (l-c)) :
    let old := (Eq.mp (congrArg (AuxReader.Factory m) e) f) B c h t Q n i J xs
    let new := f (B.submatrix id (Fin.cast e)) c (h.trans_eq e.symm) t Q n i J
      (reindex (congrArg (· - c) e) xs)
    ∃ eq : old.bits = new.bits, ∀ tape,
      new.sample (Scalar.reindex eq tape) = old.sample tape ∘ Fin.cast e := by
  subst l
  rw [SpineLaw.reindex_self]
  exact ⟨rfl,fun _ => rfl⟩

/-- The actual reader in the recorded call uses exactly these cast
columns and these children, in order and with multiplicity. -/
theorem mark_reader :
    ∃ eq : j.marks.bits = j.series.count, ∀ tape,
      j.series.read j.blank (Scalar.reindex eq tape) =
        j.marks.sample tape ∘ Fin.cast j.rank_eq.symm := by
  have t := transport j.rank_eq.symm (AuxReader.raw m j.cur.cols)
    (Projector.image j.A j.cur.start) j.cur.cut j.cur.cut_le j.point j.cur.variance n
    j.cur.result.index j.level (read (j.cur.cols-j.cur.cut) (erase j.xs))
  have eq : reindex (congrArg (· - j.cur.cut) j.rank_eq.symm)
      (read (j.cur.cols-j.cur.cut) (erase j.xs)) = j.rows := by
    rw [SpineLaw.read_reindex j.cur.remaining_eq.symm,SpineLaw.read_erase]
    exact SpineLaw.reindex_trans (congrArg (· - j.cur.cut) j.rank_eq.symm) j.cur.remaining_eq.symm j.xs
  rw [eq] at t
  exact t

/-- Mark bits vanish for an empty child list. This does not discard the
independently published chart stride. -/
theorem mark_bits :
    j.marks.bits = if j.xs.length = 0 then 0
      else (n^3+2)*Nat.clog 2 j.mass + j.cur.cut*j.stride := by
  obtain ⟨eq,_⟩ := j.mark_reader
  rw [eq]
  unfold series SeriesRows.prepare
  by_cases ne : 0 < j.rows.length
  · have h : 0 < j.xs.length := j.rows_length ▸ ne
    erw [dite_eq_left ne,ite_eq_right h.ne']
    rfl
  · have h : j.xs.length = 0 := j.rows_length ▸ Nat.eq_zero_of_not_pos ne
    erw [dite_eq_right ne,ite_eq_left h]

end Job

/-- The compatible request on a nonempty table. The actual chart
denominator may differ from that of the canonical rational input. -/
theorem Execution.reader (e : Execution ok P s z k) (ne : 0 < j.rows.length) :
    let q := j.request ne
    let a := FreshForest.args (ForestLoop.Batch.fromArgs (LayerTables.reposition j.args (plan ok).next)) (ports ok) (plan ok).next 0 0
    TreeHead.Durable a q z.mem ∧ TreeHead.Fit a q ∧
      WordsAt z.mem (ports ok).sums (LeafPorts.cumulative q) ∧
      WordsAt z.mem (ports ok).table (j.rows.flatMap vw) ∧
      WordsAt z.mem (ports ok).qs q.base.leaf.problem.widths ∧
      ChartPack.Identity (plan ok) j.current q z.mem := by
  intro q a
  obtain ⟨_,_,h⟩ := e.finished
  obtain ⟨dur,sums,rows,pairs,link⟩ := AuxEntry.reader h ne
  have fit := LayerTables.fit j.args j.raw j.cacheBase j.rows.length m j.cur.cut ok.context
    (q:=q) rfl (le_refl (plan ok).next)
  exact ⟨⟨dur.children,dur.sums,dur.table,dur.rank,dur.orig,dur.rows,dur.cut,dur.pairs,dur.stride⟩,
    fit,sums,rows,pairs,e.chart.identity link⟩

#print axioms Job.series
#print axioms Job.marks
#print axioms Job.mark_reader
#print axioms Job.mark_bits
#print axioms Execution.reader

end CVPRelease.AuxEntry
