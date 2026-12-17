import ExactCVP.ReleaseOtherRowsMemory

/-! # Passing resident data between the two returning programs -/

namespace CVPRelease.OtherRows

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)
open LabelMaterial (Buffer keepRow keepTable)

open LabelMaterial (Pairs gathered products)
variable {W : Window} {b : Bases} {s z : Memory} {v m n w : ℕ}
  {C : Twice.Cleared m n} {Y : IntTable v n} {h : Fin n → ℤ}

variable {p : LabelMaterial.Bases} {u r : ℕ} {A : IntTable u n} {ids : Pairs r u}

/-- The first pass may overwrite its own outputs. Only the new inputs
Y and second need additional protection in that pass. -/
def priorOutputs (p : LabelMaterial.Bases) (r m n : ℕ) :=
  gathered p r n ∪ products p r m

/-- Sufficient separation for retaining the *whole* LabelMaterial result,
including the original occurrence IDs, keys, and coefficient buffers.
The shared descriptors already identify the same matrix and shift. -/
structure Retain (p : LabelMaterial.Bases) (b : Bases) (u r v m n : ℕ) : Prop where
  rows : Disjoint (rg p.rows (u*n)) (payload b v m n)
  pairs : Disjoint (rg p.ids (r*2)) (payload b v m n)
  first : Disjoint (rg p.target m) (payload b v m n)
  tables : Disjoint (priorOutputs p r m n) (payload b v m n)

structure JointLayout (W : Window) (p : LabelMaterial.Bases) (b : Bases) (u r v m n : ℕ) : Prop where
  old : LabelMaterial.Layout W p u r m n
  next : Layout W b v m n
  retain : Retain p b u r v m n
  rows : Disjoint (rg b.rows (v*n)) (priorOutputs p r m n)
  second : Disjoint (rg b.second m) (priorOutputs p r m n)

theorem prior_free {q d : ℕ} (buf : Buffer W q d)
    (free : Disjoint (rg q d) (priorOutputs p r m n)) :
    Disjoint (rg q d) (LabelMaterial.writes p r m n) := by
  rw [LabelMaterial.writes_eq]
  refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_left.mpr ?_, free⟩
  intro j hj e
  have := buf.above hj
  rw [LabelMaterial.scratch_cells] at e
  omega

/-- All nine arguments survive the older code, even though 213, 214
and 216 are clobbered. The new program assigns those registers itself. -/
theorem Args.after_material (d : Args b v m n s) (l : LabelMaterial.Layout W p u r m n)
    (fr : SameOutside (LabelMaterial.writes p r m n) s z) : Args b v m n z := by
  have fixed (j : ℕ) (hi : j ≤ 230) (low : j ∉ LabelMaterial.scratch) : z j = s j := by
    apply fr
    rw [LabelMaterial.writes_eq]
    intro e
    rcases Finset.mem_union.mp e with e | e
    · exact low e
    · have above := (Finset.mem_union.mp e).elim (l.high _) l.images.above
      omega
  constructor <;> refine (fixed _ (by decide) (by decide)).trans ?_
  · exact d.num
  · exact d.cols
  · exact d.matrix
  · exact d.work
  · exact d.rows
  · exact d.second
  · exact d.out
  · exact d.count
  · exact d.shift

theorem shared (old : LabelMaterial.Result p C A h ids s) (args : Args b v m n s) :
    p.matrix = b.matrix ∧ p.shift = b.shift :=
  ⟨Int.ofNat_inj.mp (old.original.base.symm.trans args.matrix),
    Int.ofNat_inj.mp (old.material.input.args.shift.symm.trans args.shift)⟩

theorem Entry.after_material (d : Entry b C Y h s) (l : JointLayout W p b u r v m n)
    (old : LabelMaterial.Result p C A h ids z)
    (fr : SameOutside (LabelMaterial.writes p r m n) s z) : Entry b C Y h z := by
  have args := d.args.after_material l.old fr
  obtain ⟨matrix, shift⟩ := shared old args
  exact ⟨args, matrix ▸ old.original.data, shift ▸ old.material.input.shift,
    keepTable d.rows (prior_free l.next.rows l.rows) fr,
    keepRow d.second (prior_free l.next.second l.second) fr⟩

/-- Transfer in the other direction at any prefix of rowsText. -/
theorem keep_material (l : LabelMaterial.Layout W p u r m n) (next : Layout W b v m n)
    (sep : Retain p b u r v m n) (args : Args b v m n s) (old : LabelMaterial.Result p C A h ids s)
    (fr : SameOutside (writes b v m n) s z) : LabelMaterial.Result p C A h ids z := by
  obtain ⟨matrix, shift⟩ := shared old args
  have reg (j : ℕ) (lo : 210 ≤ j) (hi : j ≤ 230) (a : j ≠ 213) (c : j ≠ 214)
      (d : j ≠ 216) : j ∉ writes b v m n :=
    next.fixed (by omega) (by rw [mem_scratch]; omega)
  have matFree : Disjoint (rg p.matrix (m*n)) (payload b v m n) := matrix.symm ▸ next.matrixFree
  have shiftFree : Disjoint (rg p.shift n) (payload b v m n) := shift.symm ▸ next.shiftFree
  have input := old.material.input.transport fr (fun i lo hi => reg i lo (by omega))
    (protect l.rows sep.rows) (protect l.shift shiftFree) (protect l.pairs sep.pairs)
  have first : LabelMaterial.Original p C z := by
    refine ⟨?_,?_,?_,?_,?_, keepTable old.original.data (protect l.matrix matFree) fr,
      keepRow old.original.first (protect l.target sep.first) fr⟩ <;>
      refine (fr _ (reg _ (by decide) (by decide) (by decide) (by decide) (by decide))).trans ?_
    · exact old.original.num
    · exact old.original.base
    · exact old.original.target
    · exact old.original.mid
    · exact old.original.delta
  have gather := sep.tables.mono_left (Finset.subset_union_left (s₁ := gathered p r n))
  have prod := sep.tables.mono_left (Finset.subset_union_right (s₂ := products p r m))
  have coeff := gather.mono_left (Finset.subset_union_left (s₁ := LabelMaterial.vectors p r n))
  exact ⟨⟨input, keepTable old.material.plus
      (protect l.dest.left (coeff.mono_left Finset.subset_union_left)) fr,
    keepTable old.material.minus (protect l.dest.right (coeff.mono_left Finset.subset_union_right)) fr,
    keepRow old.material.label (protect l.label (gather.mono_left Finset.subset_union_right)) fr⟩,
    first, keepTable old.mid (protect l.images.left (prod.mono_left Finset.subset_union_left)) fr,
    keepTable old.delta (protect l.images.right (prod.mono_left Finset.subset_union_right)) fr⟩

#print axioms Entry.after_material
#print axioms keep_material

end CVPRelease.OtherRows
