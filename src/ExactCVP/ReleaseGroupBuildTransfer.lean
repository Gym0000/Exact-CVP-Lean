import ExactCVP.ReleaseGroupBuildFrame

/-! # Keeping both signed results through the register adapter and stable grouping -/

namespace CVPRelease.GroupBuild

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (TableAt RowAt Fits FitsTable ExactRun)
open Split (IntTable)
open LabelMaterial (Pairs)
open GroupSlice (packed records)
open TileRows (chosen)

open LabelMaterial (keepTable keepRow)

variable {x : Sources} {u r v m n w : ℕ} {s z : Memory}
  {C : Twice.Cleared m n} {A : IntTable u n} {Y : IntTable v n}
  {h : Fin n → ℤ} {p : Pairs r u}

variable {W : Window} {F : Finset ℕ} {g : ℕ}

theorem Entry.left (e : Entry x C A Y h p s) (d : RowPointers (plan x r v m n) s) :
    LabelMaterial.Entry (plan x r v m n).left C A h p s :=
  ⟨⟨⟨e.ports.cols, e.ports.count, e.ports.rows, e.ports.shift, e.ports.ids,
       d.plus, d.minus, d.label⟩, e.rows, e.shift, e.ids⟩,
    e.ports.num, e.ports.matrix, e.ports.first, d.mid, d.delta, e.matrix, e.first⟩

theorem Entry.right (e : Entry x C A Y h p s) (d : RowPointers (plan x r v m n) s) :
    OtherRows.Entry (plan x r v m n).right C Y h s :=
  ⟨⟨e.ports.num, e.ports.cols, e.ports.matrix, d.work, e.ports.other,
      e.ports.second, d.out, e.ports.countY, e.ports.shift⟩, e.matrix, e.shift, e.other, e.second⟩

/-- All original arrays and both sets of computed rows in one memory. -/
structure Rows (l : Plan) (C : Twice.Cleared m n) (A : IntTable u n) (Y : IntTable v n)
    (h : Fin n → ℤ) (p : Pairs r u) (s : Memory) : Prop where
  material : LabelMaterial.Result l.left C A h p s
  other : OtherRows.Result l.right C Y h s

theorem rows_exact (b : Space x u r v m n) (q : Room W x u r v m n w)
    (e : Entry x C A Y h p s) (d : RowPointers (plan x r v m n) s) (a : Bounds w C A Y h) :
    let l := plan x r v m n
    ∃ z, ExactRun W OtherRows.pipelineText s z (OtherRows.pipelineTicks r v m n)
      (OtherRows.pipelineWrites l.left l.right r v m n) ∧ Rows l C A Y h p z := by
  obtain ⟨z, path, left, right⟩ := OtherRows.pipeline_exact (joint_layout b q)
    (e.left d) (e.right d) a.toBounds a.right q.left
  exact ⟨z, path, left, right⟩

/-- The sort adapter and the sort proper may change different low words.
Both leave all the row arguments and data intact. -/
structure KeepsRows (l : Plan) (F : Finset ℕ) : Prop where
  ports : ∀ i, 210 ≤ i → i ≤ 230 → i ∉ F
  high : ∀ i, 256 < i → i < l.sorted → i ∉ F

theorem adapter_keeps (l : Plan) : KeepsRows l orderRegs := by
  constructor <;> intro i lo hi hit <;>
    rw [orderRegs, Finset.mem_union, mem_rg, Finset.mem_singleton] at hit <;> omega

theorem sort_keeps (b : Space x u r v m n) (g : ℕ) :
    KeepsRows (plan x r v m n) ((plan x r v m n).orderWrites r g) := by
  have := b.start
  constructor <;> intro i lo hi hit <;>
    have h := sort_location hit <;>
    simp only [plan] at h hi <;> omega

theorem sort_free (b : Space x u r v m n) (g : ℕ) :
    249 ∉ (plan x r v m n).orderWrites r g := by
  intro hit
  have := b.start
  have h := sort_location hit
  simp only [plan] at h
  omega

theorem KeepsRows.free {l : Plan} {a k : ℕ} (d : KeepsRows l F) (b : Below l.sorted a k) :
    Disjoint (rg a k) F :=
  Finset.disjoint_left.mpr fun i hi => d.high i (b.high.trans_le (mem_rg.mp hi).1)
    ((mem_rg.mp hi).2.trans_le b.bound)

theorem KeepsRows.original (d : KeepsRows (plan x r v m n) F)
    {a k : ℕ} (old : Below x.d a k) : Disjoint (rg a k) F := by
  apply d.free
  refine ⟨old.high, old.bound.trans ?_⟩
  simp only [plan]
  omega

theorem Rows.keep (old : Rows (plan x r v m n) C A Y h p s) (b : Space x u r v m n)
    (d : KeepsRows (plan x r v m n) F) (fr : SameOutside F s z) :
    Rows (plan x r v m n) C A Y h p z := by
  have reg (i : ℕ) (lo : 210 ≤ i) (hi : i ≤ 230) := fr i (d.ports i lo hi)
  have := b.start
  have mat := old.material
  have y := old.other.input
  have matrix := keepTable y.matrix (d.original b.matrix) fr
  have shift := keepRow y.shift (d.original b.shift) fr
  have input := mat.material.input.transport fr (fun i lo hi _ _ _ => d.ports i lo (by omega))
    (d.original b.rows) (d.original b.shift) (d.original b.ids)
  have left : LabelMaterial.Original (plan x r v m n).left C z :=
    ⟨(reg _ (by decide) (by decide)).trans mat.original.num,
     (reg _ (by decide) (by decide)).trans mat.original.base,
     (reg _ (by decide) (by decide)).trans mat.original.target,
     (reg _ (by decide) (by decide)).trans mat.original.mid,
     (reg _ (by decide) (by decide)).trans mat.original.delta,
     matrix, keepRow mat.original.first (d.original b.first) fr⟩
  have right : OtherRows.Args (plan x r v m n).right v m n z := by
    constructor <;> refine (reg _ (by decide) (by decide)).trans ?_
    · exact y.args.num
    · exact y.args.cols
    · exact y.args.matrix
    · exact y.args.work
    · exact y.args.rows
    · exact y.args.second
    · exact y.args.out
    · exact y.args.count
    · exact y.args.shift
  refine ⟨⟨⟨input, keepTable mat.material.plus (d.free ?_) fr,
    keepTable mat.material.minus (d.free ?_) fr, keepRow mat.material.label (d.free ?_) fr⟩,
    left, keepTable mat.mid (d.free ?_) fr, keepTable mat.delta (d.free ?_) fr⟩,
    ⟨right, matrix, shift, keepTable y.rows (d.original b.other) fr,
      keepRow y.second (d.original b.second) fr⟩, keepTable old.other.out (d.free ?_) fr⟩
  all_goals constructor <;> simp only [plan] <;> omega

/-- The keys are read straight from the materialized stream, with n radix
passes. No key dictionary, provenance, or permutation is supplied. -/
theorem Rows.orderInput {l : Plan} (old : Rows l C A Y h p s)
    (q : OrderPointers l r n s) :
    GroupOrder.Input s l.left.label l.sorted l.tab l.stop l.desc n (packed A p) :=
  ⟨q.args.keys, q.args.sorted, q.args.rows, q.args.desc, q.args.bits, q.args.tab, q.args.stop,
    fun i => (old.material.material.label i).trans (GroupSlice.packed_eq A p i).symm⟩

#print axioms rows_exact
#print axioms Rows.keep
#print axioms Rows.orderInput

end CVPRelease.GroupBuild
