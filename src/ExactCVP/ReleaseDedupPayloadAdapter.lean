import ExactCVP.ReleaseDedupPayloadCode

/-! # Installing the two-word source and replaying the position stream -/

namespace CVPRelease.DedupPayload

open LinftySVP.Algorithm
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, run → execute,
  addressBits → addrBits, bits → bitCount
open Split (IntTable)
open DistinctRows (Bases chosen Materialized workspace)
open Edge (TableAt FitsTable)
open LinftySVP.Algorithm.Structured.Op renaming instruction → opInstruction, eval → evalOp,
  writeAddress → opWrite

variable {W : Window} {B : Bases} {src dst r m w k : ℕ} {s v z : Mem}
  {X : IntTable r m} {Y : IntTable r 2}

theorem adapt_exact (lay : Layout W B src dst r m)
    (rowPtr : s 217 = (B.dest : ℤ)) (srcPtr : s 220 = (src : ℤ)) (dstPtr : s 221 = (dst : ℤ)) :
    ∃ u, Edge.ExactRun W (block adaptOps) s u 5 adaptWrites ∧
      u 28 = (B.dest : ℤ) ∧ u 218 = (src : ℤ) ∧ u 219 = 2 ∧ u 217 = (dst : ℤ) := by
  have room := lay.pairs.room
  have ws : addrBits src ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans lay.pairs.bound)
  have wd : addrBits dst ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans lay.out.bound)
  have wr : addrBits B.dest ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans lay.rows.dest.bound)
  have one : bitCount (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have two : bitCount (2 : ℤ) ≤ (W.env 0).width := address_word (i := 2) (by omega)
  refine ⟨_, Edge.ExactRun.ofBlock adaptOps ?_ ?_, ?_⟩
  · simp [adaptOps, safeBlock, safeOp, Named.Op.lower, opInstruction, evalOp, operands,
      memoryAddresses, Finsupp.update_apply, rowPtr, srcPtr, dstPtr, ws, wd, wr, one, two]
    omega
  · simp [adaptOps, adaptWrites, writesIn, Named.Op.lower, opWrite]
  · simp [adaptOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, rowPtr, srcPtr, dstPtr]

theorem restore_exact (lay : Layout W B src dst r m) (saved : s 28 = (B.dest : ℤ)) :
    ∃ u, Edge.ExactRun W (block restoreOps) s u 2 restoreWrites ∧ u 217 = (B.dest : ℤ) := by
  have room := lay.pairs.room
  have wr : addrBits B.dest ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans lay.rows.dest.bound)
  have one : bitCount (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  refine ⟨_, Edge.ExactRun.ofBlock restoreOps ?_ ?_, ?_⟩
  · simp [restoreOps, safeBlock, safeOp, Named.Op.lower, opInstruction, evalOp, operands,
      memoryAddresses, Finsupp.update_apply, saved, wr, one]
    omega
  · simp [restoreOps, restoreWrites, writesIn, Named.Op.lower, opWrite]
  · simp [restoreOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, saved]

/-- The adapter and restoration perform only direct operations. Between
them the observer sees precisely the indexed two-word loads and stores. -/
def secondLog (src ids dst : ℕ) (Y : IntTable r 2) (ys : List (Fin r)) : Edge.Log :=
  List.replicate 5 none ++ (DistinctRows.gatherLog src ids dst Y ys ++ [none, none])

theorem secondLog_length (src ids dst : ℕ) (Y : IntTable r 2) (ys : List (Fin r)) :
    (secondLog src ids dst Y ys).length = secondTicks ys.length := by
  rw [secondLog, List.length_append, List.length_replicate, List.length_append,
    DistinctRows.gatherLog_length]
  rfl

theorem secondLog_stored (src ids dst : ℕ) (Y : IntTable r 2) (ys : List (Fin r)) :
    (secondLog src ids dst Y ys).flatMap DistinctRows.stored = (ys.map Y).flatMap List.ofFn := by
  simp [secondLog, List.replicate_succ, DistinctRows.stored, DistinctRows.gatherLog_stored]

/-- A separate paid pass for any in-bounds position list. The stream and
count already reside in memory. The adapter never changes either of them. -/
theorem second_exact {ys : List (Fin r)} (lay : Layout W B src dst r m) (len : ys.length ≤ r)
    (rowPtr : s 217 = (B.dest : ℤ)) (srcPtr : s 220 = (src : ℤ)) (dstPtr : s 221 = (dst : ℤ))
    (stream : s 204 = (B.ids : ℤ)) (count : s 22 = (ys.length : ℤ))
    (read : ∀ j : Fin ys.length, s (B.ids+j.val) = ((ys.get j).val : ℤ))
    (data : TableAt s src Y) (fit : FitsTable (W.env 0).width Y) :
    ∃ y, Edge.ExactRun W second s y (secondTicks ys.length) (secondWrites dst ys.length) ∧
      Edge.Observed second s (secondLog src B.ids dst Y ys) ∧
      y 217 = (B.dest : ℤ) ∧ Materialized y dst (ys.map Y) := by
  obtain ⟨t, adapt, saved, base, stride, dest⟩ := adapt_exact lay rowPtr srcPtr dstPtr
  have fr := adapt.frame
  have high := lay.pairs.high
  have ids := lay.rows.sort.output.high
  have same (a : ℕ) (lo : 256 < a) := fr a (by
    simp only [adaptWrites, Finset.mem_insert, Finset.mem_singleton]
    omega)
  have ready : DistinctRows.GatherInput src B.ids dst Y ys t :=
    ⟨⟨base, stride, (fr _ (by decide)).trans stream, (fr _ (by decide)).trans count, dest⟩,
      fun i j => (same _ (by omega)).trans (data i j),
      fun j => (same _ (by omega)).trans (read j)⟩
  have gather := DistinctRows.gather_accesses (lay.gather len) ready lay.rows.sort.pack.count fit
  obtain ⟨u, path, _, mat⟩ := DistinctRows.gather_exact (lay.gather len) ready
    lay.rows.sort.pack.count fit
  have pre := path.frame
  have hi := lay.out.high
  have keep := (pre 28 (by rw [DistinctRows.mem_gatherWrites]; omega)).trans saved
  obtain ⟨y, restore, ptr⟩ := restore_exact lay keep
  have post := restore.frame
  have alog : Edge.Observed (block adaptOps) s (List.replicate 5 none) :=
    Edge.Observed.ops _ (by simp [adaptOps, Named.Op.lower]) rfl
  have rlog : Edge.Observed (block restoreOps) u [none, none] :=
    Edge.Observed.ops _ (by simp [restoreOps, Named.Op.lower]) rfl
  have obs := alog.seq adapt rfl (gather.seq path (DistinctRows.gatherLog_length ..) rlog)
  have sub₁ : adaptWrites ⊆ secondWrites dst ys.length := Finset.subset_union_left
  have sub₂ : DistinctRows.gatherWrites dst ys.length 2 ⊆ secondWrites dst ys.length :=
    Finset.subset_union_left.trans Finset.subset_union_right
  have sub₃ : restoreWrites ⊆ secondWrites dst ys.length :=
    Finset.subset_union_right.trans Finset.subset_union_right
  have run := (adapt.enlarge sub₁).seq ((path.enlarge sub₂).seq (restore.enlarge sub₃))
  refine ⟨y, run, obs, ptr, (post _ (by decide)).trans mat.count, ?_⟩
  intro i j
  exact (post _ (by simp only [restoreWrites, Finset.mem_insert, Finset.mem_singleton]
                    omega)).trans (mat.table i j)

/-- Bounded-run form of the second pass for composition. -/
theorem second_run {ys : List (Fin r)} (lay : Layout W B src dst r m) (len : ys.length ≤ r)
    (rowPtr : s 217 = (B.dest : ℤ)) (srcPtr : s 220 = (src : ℤ)) (dstPtr : s 221 = (dst : ℤ))
    (stream : s 204 = (B.ids : ℤ)) (count : s 22 = (ys.length : ℤ))
    (read : ∀ j : Fin ys.length, s (B.ids+j.val) = ((ys.get j).val : ℤ))
    (data : TableAt s src Y) (fit : FitsTable (W.env 0).width Y) :
    Runs W second s (secondTicks ys.length) (secondWrites dst ys.length)
      (fun u => u 217 = (B.dest : ℤ) ∧ Materialized u dst (ys.map Y)) := by
  obtain ⟨_, path, _, result⟩ := second_exact lay len rowPtr srcPtr dstPtr stream count read data fit
  exact path.runs result

#print axioms secondLog_length
#print axioms secondLog_stored
#print axioms adapt_exact
#print axioms restore_exact
#print axioms second_exact
#print axioms second_run

end CVPRelease.DedupPayload
