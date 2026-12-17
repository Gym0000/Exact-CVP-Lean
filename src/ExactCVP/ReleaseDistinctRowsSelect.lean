import ExactCVP.ReleaseDistinctRowsLayout

/-! # Packing and chronological ID selection -/

namespace CVPRelease.DistinctRows

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, bits → bitCount, addressBits → addrBits
open LinftySVP.Algorithm.Structured.Op renaming instruction → opInstruction, eval → evalOp, writeAddress → opWrite
open Edge (ExactRun)
open Split (IntTable)

variable {W : Window} {m v u : Mem} {n d w p k src : ℕ} {B : Bases}
variable {X : IntTable n d} {Y : IntTable n p}

/-- Original occurrence IDs in the exact order in which they are gathered. -/
def chosen (w : ℕ) (X : IntTable n d) := StableLast.lastIDs (PackRows.keys w X)

theorem chosen_length (w : ℕ) (X : IntTable n d) : (chosen w X).length ≤ n :=
  StableLast.lastIDs_length _

theorem chosen_order (fit : Edge.FitsTable w X) :
    (chosen w X).map X = TableRows.distinct (List.ofFn X) :=
  StableLast.map_vectors X (PackRows.keys_eq_iff fit)

theorem mem_chosen (fit : Edge.FitsTable w X) (i : Fin n) :
    i ∈ chosen w X ↔ ∀ j, i < j → X i ≠ X j := by
  rw [chosen, StableLast.mem_lastIDs]
  simp only [ne_eq, PackRows.keys_eq_iff fit]

abbrev Selection (m : Mem) (B : Bases) (w : ℕ) (X : IntTable n d) (v : Mem) : Prop :=
  StableLast.Result m B.keys B.marks B.ids (PackRows.keyBits w d) (PackRows.keys w X) v

def selectTicks (n d w : ℕ) :=
  PackRows.packTicks n d w + (2 + StableLast.ticks n (PackRows.keyBits w d))

theorem link_run (lay : Layout W B n d p) (args : Args m B n d w)
    (packed : PackRows.Packed m B.source B.keys w X v) :
    Runs W (block linkOps) v 2 linkWrites
      (StableLast.Input · B.keys B.marks B.ids (PackRows.keyBits w d) (PackRows.keys w X)) := by
  have marks := (packed.saved.descriptors 215 (by decide) (by decide)).trans args.marks
  have ids := (packed.saved.descriptors 216 (by decide) (by decide)).trans args.ids
  have room := lay.sort.pack.room
  have a := lay.sort.idEnd
  have b := lay.sort.output.bound
  have wm : addrBits B.marks ≤ (W.env 0).width := address_word (by omega)
  have wi : addrBits B.ids ≤ (W.env 0).width := address_word (by omega)
  have wo : bitCount (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W linkOps v := by
    simp [linkOps, safeBlock, safeOp, Named.Op.lower, opInstruction, evalOp, operands,
      memoryAddresses, Finsupp.update_apply, marks, ids, packed.ready.one, wm, wi, wo]
    omega
  have written : writesIn linkWrites linkOps v := by
    simp [linkOps, linkWrites, writesIn, Named.Op.lower, opWrite]
  have path := ExactRun.ofBlock linkOps safe written
  apply path.runs
  refine ⟨⟨(path.frame _ (by decide)).trans packed.ready.dest, ?_,
    (path.frame _ (by decide)).trans packed.ready.rows, ?_⟩,
    (path.frame _ (by decide)).trans packed.ready.count, ?_⟩
  · simp [linkOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, marks, packed.ready.one]
  · simp [linkOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, ids, packed.ready.one]
  · intro i
    have high := lay.sort.pack.destHigh
    exact (path.frame _ (by simp only [linkWrites, Finset.mem_insert, Finset.mem_singleton]
                            omega)).trans (packed.keysAt i)

/-- The result is framed against the caller's original memory, including
the part of the ID range past the restored list. -/
theorem selectIDs_run (lay : Layout W B n d p) (input : Input B w X m)
    (fit : Edge.FitsTable w X) (hw : width n d w ≤ W.width) :
    Runs W selectIDs m (selectTicks n d w) (selectWrites B n) (Selection m B w X) := by
  obtain ⟨wide, pairs⟩ := lay.packWidth hw
  apply (PackRows.pack_run lay.sort.pack ⟨input.args.pack, input.table⟩ fit wide).seq
  intro v fr packed
  apply (link_run lay input.args packed).seq
  intro u reg ready
  apply (StableLast.stableLast_run (lay.sort.radix wide) lay.sort.output
    (PackRows.keys_lt fit) pairs ready).result
  intro z _ h
  refine ⟨⟨h.output.args, h.output.flags, h.output.words, h.output.count, ?_⟩,
    h.source, h.keys, h.place, h.done⟩
  intro j hj jn
  have high := lay.sort.output.high
  have sep := lay.sort.output.keys
  unfold apart at sep
  exact (h.output.untouched j hj jn).trans ((fr.union_trans reg) _ (by
    simp only [Finset.mem_union, PackRows.mem_packWrites, linkWrites, Finset.mem_insert,
      Finset.mem_singleton]
    omega))

/-- The original dimension is charged by the data width even with no rows. -/
theorem alias_run (lay : Layout W B n d d) (args : Args m B n d w)
    (hw : width n d w ≤ W.width) (fr : SameOutside (selectWrites B n) m v) :
    Runs W (block aliasOps) v 3 aliasWrites
      (fun u => u 218 = (B.source : ℤ) ∧ u 219 = (d : ℤ)) := by
  have base := (lay.select_reg fr 210 (by decide) (by decide)).trans args.pack.source
  have dim := (lay.select_reg fr 212 (by decide) (by decide)).trans args.pack.dim
  have room := lay.sort.pack.room
  have endSrc := lay.sort.pack.sourceEnd
  have ws : addrBits B.source ≤ (W.env 0).width := address_word (by omega)
  have wd : addrBits d ≤ (W.env 0).width := by
    have h := (lay.packWidth hw).1
    unfold PackRows.wordWidth at h
    have dimLe := PackRows.dim_le w d
    exact (Setup.size_self d).trans (by omega)
  have wo : bitCount (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  apply Runs.block
  · simp [aliasOps, safeBlock, safeOp, Named.Op.lower, opInstruction, evalOp, operands,
      memoryAddresses, Finsupp.update_apply, base, dim, ws, wd, wo]
    omega
  · simp [aliasOps, aliasWrites, writesIn, Named.Op.lower, opWrite]
  · simp [aliasOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, base, dim]

#print axioms chosen
#print axioms chosen_order
#print axioms selectTicks
#print axioms link_run
#print axioms selectIDs_run
#print axioms alias_run

end CVPRelease.DistinctRows
