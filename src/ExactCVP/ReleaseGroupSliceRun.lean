import ExactCVP.ReleaseGroupSliceBody

/-! # Exact time, writes and contents of one complete extraction -/

namespace CVPRelease.GroupSlice

open LinftySVP.Algorithm (Memory)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Log Observed)
open Split (IntTable)
open DistinctRows (Materialized stored)

variable {W : Window} {s v : Memory} {r g m j a k p c d : ℕ} {B : Bases}
  {is : List (Fin r)} {X Y : IntTable r m} {D : IntTable r 2}

def accessLog (B : Bases) (j a : ℕ) (X Y : IntTable r m) (D : IntTable r 2)
    (is : List (Fin r)) : Log :=
  headerLog B.desc j a is.length ++ (bodyLog B a X Y D is ++ [none, none])

/-- Every observed store is a destination word. The sequence consists of
the complete midpoint table, then all differences, then all ID pairs. -/
theorem stores (B : Bases) (j a : ℕ) (X Y : IntTable r m) (D : IntTable r 2)
    (is : List (Fin r)) :
    (accessLog B j a X Y D is).flatMap stored =
      (is.map X).flatMap List.ofFn ++ (is.map Y).flatMap List.ofFn ++
        (is.map D).flatMap List.ofFn := by
  simp [accessLog, headerLog, bodyLog, copyLog, stored, DistinctRows.gatherLog_stored]

structure Result (B : Bases) (g j a : ℕ) (X Y : IntTable r m) (D : IntTable r 2)
    (is : List (Fin r)) (s v : Memory) : Prop extends Copied B X Y D is v where
  saved : Preserved B r g m is.length s v
  args : Args B r m j v
  slice : Slice B g j a is v
  tables : Tables B X Y D v
  start : v 216 = (a : ℤ)

theorem map_row {T : IntTable r p} (mat : Materialized v d (is.map T))
    (i : Fin is.length) : Edge.RowAt v (d+i.val*p) (T (is.get i)) := by
  have hi : i.val < (is.map T).length := by simp
  simpa [List.get_eq_getElem] using mat.table ⟨i.val, hi⟩

/-- Trace each of the three output rows to the identical physical ID
lookup, preserving the distinction between a record ID and its two-word payload. -/
theorem Result.read (h : Result B g j a X Y D is s v) (i : Fin is.length) :
    let t := is.get i
    v (B.sorted+a+i.val) = (t.val : ℤ) ∧
    (∀ e : Fin m, v (B.outW+i.val*m+e.val) = s (B.mid+t.val*m+e.val)) ∧
    (∀ e : Fin m, v (B.outZ+i.val*m+e.val) = s (B.delta+t.val*m+e.val)) ∧
    ∀ e : Fin 2, v (B.outIDs+i.val*2+e.val) = s (B.pairs+t.val*2+e.val) := by
  let t := is.get i
  refine ⟨Radix.ids_iff.mpr h.slice.stream i.val i.isLt, ?_, ?_, ?_⟩
  · intro e
    rw [map_row h.mid i e, ← h.tables.mid t e]
    exact h.saved.inputs _ (by
      simp only [sources, Finset.mem_union]
      exact .inl (.inl (.inl (.inl (Edge.row_mem _ t e)))))
  · intro e
    rw [map_row h.delta i e, ← h.tables.delta t e]
    exact h.saved.inputs _ (by
      simp only [sources, Finset.mem_union]
      exact .inl (.inl (.inl (.inr (Edge.row_mem _ t e)))))
  · intro e
    rw [map_row h.pairs i e, ← h.tables.pairs t e]
    exact h.saved.inputs _ (by
      simp only [sources, Finset.mem_union]
      exact .inl (.inl (.inr (Edge.row_mem _ t e))))

theorem groupSlice_exact (l : Layout W B r g m c) (room : is.length ≤ c)
    (args : Args B r m j s) (data : Tables B X Y D s) (h : Slice B g j a is s)
    (fit : Fits (W.env 0).width X Y D) :
    ∃ v, Trace W groupSlice s v (ticks is.length m) (writes B is.length m)
        (accessLog B j a X Y D is) ∧ Result B g j a X Y D is s v := by
  obtain ⟨u, hd, loaded⟩ := header_exact l args h
  have first : Trace W header s u 9 (writes B is.length m) (headerLog B.desc j a is.length) :=
    ⟨hd.enlarge Finset.subset_union_left, header_accesses l args h, rfl⟩
  have ready : Ready B r g m a is.length s u := ⟨preserved l room first.frame, loaded⟩
  obtain ⟨y, mid, copies⟩ := body_exact l room args data h fit ready
  have after := loaded.keep l mid.frame
  have bound := l.desc.bound
  obtain ⟨v, endPath, base⟩ := restore_exact l.desc.room (by omega : B.desc ≤ W.hi) after.saved
  have sub : ({23,204} : Finset ℕ) ⊆ headRegs := by decide
  have last : Trace W (block restoreOps) y v 2 (writes B is.length m) [none,none] :=
    ⟨endPath.enlarge (sub.trans Finset.subset_union_left),
      Observed.ops _ (by simp [restoreOps, Named.Op.lower]) rfl, rfl⟩
  have path := first.seq ((mid.enlarge Finset.subset_union_right).seq last)
  have keep := preserved l room path.frame
  exact ⟨v, path, copies.restore l endPath.frame, keep, keep.args args base,
    keep.slice h, keep.tables data, (endPath.frame _ (by decide)).trans after.start⟩

/-- The exact tick budget and prefix footprint depend only on the length
read from the descriptor and the row dimension. -/
theorem groupSlice_run (l : Layout W B r g m c) (room : is.length ≤ c)
    (args : Args B r m j s) (data : Tables B X Y D s) (h : Slice B g j a is s)
    (fit : Fits (W.env 0).width X Y D) :
    Runs W groupSlice s (ticks is.length m) (writes B is.length m) (Result B g j a X Y D is s) := by
  obtain ⟨_, path, post⟩ := groupSlice_exact l room args data h fit
  exact path.toExactRun.runs post

theorem contract (l : Layout W B r g m c) (room : is.length ≤ c)
    (args : Args B r m j s) (data : Tables B X Y D s) (h : Slice B g j a is s)
    (fit : Fits (W.env 0).width X Y D) :
    Runs W groupSlice s (ticks is.length m) (writes B is.length m)
      (fun v => Result B g j a X Y D is s v ∧ SameOutside (writes B is.length m) s v) ∧
    PrefixIn groupSlice s (ticks is.length m) (writes B is.length m) ∧
    Observed groupSlice s (accessLog B j a X Y D is) ∧
    (accessLog B j a X Y D is).length = ticks is.length m := by
  obtain ⟨_, path, post⟩ := groupSlice_exact l room args data h fit
  exact ⟨path.toExactRun.runs ⟨post, path.frame⟩, path.writes, path.accesses, path.length⟩

#print axioms stores
#print axioms Result.read
#print axioms groupSlice_exact
#print axioms groupSlice_run
#print axioms contract

end CVPRelease.GroupSlice
