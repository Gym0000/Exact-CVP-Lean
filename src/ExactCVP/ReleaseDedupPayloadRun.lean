import ExactCVP.ReleaseDedupPayloadFrame

/-! # Physical deduplication with aligned, dense two-word records -/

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

variable {W : Window} {B : Bases} {src dst r m w k : ℕ} {s v z : Mem}
  {X : IntTable r m} {Y : IntTable r 2}

/-- Both outputs are specified by exactly the same list of input positions.
The original descriptor is ready for the caller again on return. -/
structure Result (s : Mem) (B : Bases) (src dst w : ℕ) (X : IntTable r m) (Y : IntTable r 2)
    (z : Mem) : Prop where
  input : Input B src dst w X Y z
  fit : FitsTable w X
  selected : StableLast.Output s B.marks B.ids (PackRows.keys w X) z
  rows : Materialized z B.dest ((chosen w X).map X)
  pairs : Materialized z dst ((chosen w X).map Y)

theorem keep_selection (lay : Layout W B src dst r m)
    (out : StableLast.Output s B.marks B.ids (PackRows.keys w X) v)
    (fr : SameOutside (secondWrites dst (chosen w X).length) v z) :
    StableLast.Output s B.marks B.ids (PackRows.keys w X) z := by
  have hi := lay.out.high
  have len := DistinctRows.chosen_length w X
  have work := (second_frame lay len fr).1
  have id (j : ℕ) (hj : j < r) : z (B.ids+j) = v (B.ids+j) :=
    work _ (DistinctRows.mem_workspace.mpr (.inr (.inr (by omega))))
  have reg (a : ℕ) (h : a = 22 ∨ 200 ≤ a ∧ a ≤ 206) : z a = v a :=
    fr a (by rw [mem_secondWrites, mem_rg]; omega)
  refine ⟨⟨(reg _ (by decide)).trans out.args.work, (reg _ (by decide)).trans out.args.rows,
    (reg _ (by decide)).trans out.args.dest⟩, ?_, ?_, (reg _ (by decide)).trans out.count,
    fun j hj hr => (id j hr).trans (out.untouched j hj hr)⟩
  · intro i
    exact (work _ (DistinctRows.mem_workspace.mpr (.inr (.inl (by omega))))).trans (out.flags i)
  · apply Radix.ids_iff.mp
    intro j hj
    exact (id j (hj.trans_le len)).trans ((Radix.ids_iff.mpr out.words) j hj)

/-- The physical state returned by the first gather already contains all
inputs required by the second pass. Its register frame supplies the two
caller pointers. Its position words serve as the only lookup stream. -/
theorem handoff (lay : Layout W B src dst r m)
    (input : Input B src dst w X Y s) (fit : FitsTable w X)
    (wide : FitsTable (W.env 0).width Y) (row : DistinctRows.Result s B w X v) :
    let ys := chosen w X
    ∃ z, Edge.ExactRun W second v z (secondTicks ys.length) (secondWrites dst ys.length) ∧
      Edge.Observed second v (secondLog src B.ids dst Y ys) ∧ Result s B src dst w X Y z := by
  have len := DistinctRows.chosen_length w X
  have data : TableAt v src Y := by
    intro i j
    have cell := Edge.row_mem src i j
    have hi := lay.pairs.high
    exact (row.saved.caller _ (by omega) (Finset.disjoint_left.mp lay.srcWork cell)
      (fun h => Finset.disjoint_left.mp lay.srcRows cell
        (rg_mono (Nat.mul_le_mul_right m len) h))).trans (input.pairs i j)
  have ptr := row.saved.descriptors
  obtain ⟨z, path, obs, dest, pairs⟩ := second_exact lay len row.original.args.dest
    ((ptr _ (by decide) (by decide)).trans input.args.srcPtr)
    ((ptr _ (by decide) (by decide)).trans input.args.dstPtr)
    row.original.args.stream row.original.args.count row.original.read data wide
  have last := path.frame
  obtain ⟨saved, exponent⟩ := supplied_frame lay len (row.saved.frame.union_trans last)
  have out := keep_selection lay row.selected.output last
  refine ⟨z, path, obs, saved.input input exponent dest, fit, out, ?_, pairs⟩
  have mat := row.rows
  rw [← row.order] at mat
  refine ⟨by simpa [chosen] using out.count, ?_⟩
  intro i j
  have sub : ((chosen w X).map X).length ≤ r := by simpa using len
  exact ((second_frame lay len last).2 _
    (rg_mono (Nat.mul_le_mul_right m sub) (Edge.row_mem B.dest i j))).trans (mat.table i j)

/-- The precise write prefix stops at the returned count in both outputs.
The second pass depends only on the count, positions and source tables left
by the first pass and the two extra pointer arguments. -/
theorem dedupPayload_run_precise (lay : Layout W B src dst r m)
    (input : Input B src dst w X Y s) (fit : FitsTable w X)
    (hw : DistinctRows.width r m w ≤ W.width) (wide : FitsTable (W.env 0).width Y) :
    Runs W dedupPayload s (ticksFor r m w (chosen w X).length)
      (writes B dst r m (chosen w X).length) (Result s B src dst w X Y) := by
  apply (DistinctRows.distinctRows_run_precise lay.rows
    ⟨input.args.rows, input.rows⟩ fit hw).seq
  intro v _ row
  obtain ⟨_, path, _, result⟩ := handoff lay input fit wide row
  exact path.runs result

theorem secondTicks_eq (k : ℕ) : secondTicks k = 31*k+12 := by
  rw [secondTicks, DistinctRows.gather_rate]
  ring

theorem ticksFor_le (len : k ≤ r) : ticksFor r m w k ≤ ticks r m w := by
  apply Nat.add_le_add (DistinctRows.ticksFor_le len)
  rw [secondTicks_eq, secondTicks_eq]
  omega

/-- Budget and footprint known before executing the selector. -/
theorem dedupPayload_run (lay : Layout W B src dst r m)
    (input : Input B src dst w X Y s) (fit : FitsTable w X)
    (hw : DistinctRows.width r m w ≤ W.width) (wide : FitsTable (W.env 0).width Y) :
    Runs W dedupPayload s (ticks r m w) (writes B dst r m r) (Result s B src dst w X Y) :=
  (dedupPayload_run_precise lay input fit hw wide).mono
    (writes_sub (DistinctRows.chosen_length w X)) (ticksFor_le (DistinctRows.chosen_length w X))
    (fun _ _ h => h)

/-- Entry for raw signed words, without a separate logical witness for either table. -/
theorem from_memory (lay : Layout W B src dst r m) (args : Args s B src dst r m w)
    (fit : Edge.RegionFits s B.source (r*m) w) (hw : DistinctRows.width r m w ≤ W.width)
    (wide : Edge.RegionFits s src (r*2) (W.env 0).width) :
    Runs W dedupPayload s (ticks r m w) (writes B dst r m r)
      (Result s B src dst w (Edge.tableView s B.source r m) (Edge.tableView s src r 2)) :=
  dedupPayload_run lay ⟨args, fun _ _ => rfl, fun _ _ => rfl⟩ fit.rows hw wide.rows

#print axioms secondTicks_eq
#print axioms ticksFor_le
#print axioms keep_selection
#print axioms handoff
#print axioms dedupPayload_run_precise
#print axioms dedupPayload_run
#print axioms from_memory

end CVPRelease.DedupPayload
