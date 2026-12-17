import ExactCVP.ReleaseDistinctRowsGather

/-! # Caller layout, link registers and workspace -/

namespace CVPRelease.DistinctRows

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem
open Split (IntTable)
open StableLast (Area)

structure Bases where
  source : ℕ
  keys : ℕ
  marks : ℕ
  ids : ℕ
  dest : ℕ

/-- The three high areas of the selection stage. -/
def workspace (B : Bases) (n : ℕ) :=
  rg B.keys n ∪ rg B.marks n ∪ rg B.ids n

def linkWrites : Finset ℕ := {201, 204}
def aliasWrites : Finset ℕ := {23, 218, 219}
def selectWrites (B : Bases) (n : ℕ) :=
  PackRows.packWrites B.keys n ∪ (linkWrites ∪ Distinct.sortDistinctWrites B.marks B.ids n)
def writes (B : Bases) (n k p : ℕ) :=
  selectWrites B n ∪ (aliasWrites ∪ gatherWrites B.dest k p)
def mappedWrites (B : Bases) (n k p : ℕ) :=
  selectWrites B n ∪ gatherWrites B.dest k p

/-- Capacity n for each ID range and n rows for the destination.
All separations concern cells, with the sort's usual interval hypotheses. -/
structure Layout (W : Window) (B : Bases) (n d p : ℕ) : Prop where
  sort : PackRows.SortLayout W B.source B.keys B.marks B.ids n d
  inputFree : Disjoint (rg B.source (n*d)) (rg B.marks n ∪ rg B.ids n)
  dest : Area W B.dest (n*p)
  destFree : Disjoint (workspace B n) (rg B.dest (n*p))
  separate : Disjoint (rg B.source (n*d)) (rg B.dest (n*p))

/-- Read-only side table in the mapped case. It may overlap the key input. -/
structure PayloadLayout (W : Window) (B : Bases) (src n p : ℕ) : Prop where
  area : Area W src (n*p)
  free : Disjoint (rg src (n*p)) (workspace B n)
  separate : Disjoint (rg src (n*p)) (rg B.dest (n*p))

structure Args (m : Mem) (B : Bases) (n d w : ℕ) : Prop where
  pack : PackRows.Args m B.source B.keys n d w
  marks : m 215 = (B.marks : ℤ)
  ids : m 216 = (B.ids : ℤ)
  dest : m 217 = (B.dest : ℤ)

structure Input (B : Bases) (w : ℕ) (X : IntTable n d) (m : Mem) : Prop where
  args : Args m B n d w
  table : Edge.TableAt m B.source X

structure Payload (src : ℕ) (Y : IntTable n p) (m : Mem) : Prop where
  base : m 218 = (src : ℤ)
  stride : m 219 = (p : ℤ)
  table : Edge.TableAt m src Y

/-- Sufficient window payload, before the automatic address allowance. -/
def width (n d w : ℕ) :=
  max (PackRows.keyBits w d + w) (if n = 0 then 0 else n.log2+1)

theorem width_eq (n d w : ℕ) : width n d w = max (PackRows.keyBits w d + w) n.size := by
  have bits : (if n = 0 then 0 else n.log2+1) = n.size := by
    by_cases h : n = 0
    · simp [h]
    rw [ite_eq_right h]
    exact le_antisymm (Nat.lt_size.mpr (Nat.log2_self_le h)) (Nat.size_le.mpr Nat.lt_log2_self)
  rw [width, bits]

/-- The caller may allocate exactly n*d + 3*n + n*p consecutive words. -/
def adjacent (base n d : ℕ) : Bases :=
  ⟨base, base+n*d, base+n*d+n, base+n*d+2*n, base+n*d+3*n⟩

variable {W : Window} {m v u : Mem} {n d w p k src : ℕ} {B : Bases}
variable {X : IntTable n d} {Y : IntTable n p}

theorem mem_workspace {a : ℕ} : a ∈ workspace B n ↔
    (B.keys ≤ a ∧ a < B.keys+n) ∨ (B.marks ≤ a ∧ a < B.marks+n) ∨
    (B.ids ≤ a ∧ a < B.ids+n) := by
  simp only [workspace, Finset.mem_union, mem_rg, or_assoc]

theorem mem_selectWrites {a : ℕ} : a ∈ selectWrites B n ↔
    (20 ≤ a ∧ a < 30) ∨ (200 ≤ a ∧ a ≤ 206) ∨ a = 256 ∨ a ∈ workspace B n := by
  simp only [selectWrites, Finset.mem_union, PackRows.mem_packWrites, linkWrites,
    Finset.mem_insert, Finset.mem_singleton, Distinct.mem_sortDistinctWrites, mem_workspace]
  omega

theorem mem_writes {a : ℕ} : a ∈ writes B n k p ↔
    (20 ≤ a ∧ a < 30) ∨ (200 ≤ a ∧ a ≤ 206) ∨ a = 218 ∨ a = 219 ∨
    a = 256 ∨ a ∈ workspace B n ∨ a ∈ rg B.dest (k*p) := by
  simp only [writes, Finset.mem_union, mem_selectWrites, aliasWrites, Finset.mem_insert,
    Finset.mem_singleton, mem_gatherWrites, mem_rg, mem_workspace]
  omega

theorem Layout.adjacent_layout {base : ℕ} (high : 256 < base)
    (bound : base+n*d+3*n+n*p ≤ W.hi) : Layout W (adjacent base n d) n d p := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, Or.inl ?_, ⟨?_, ?_, Or.inl ?_, Or.inl ?_⟩⟩,
    ?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [Finset.disjoint_left, mem_workspace, Finset.mem_union, mem_rg, adjacent] <;>
    intros <;> omega

theorem Layout.high (lay : Layout W B n d p) {a : ℕ} (mem : a ∈ workspace B n) : 256 < a := by
  have := lay.sort.pack.destHigh
  have := lay.sort.idHigh
  have := lay.sort.output.high
  rw [mem_workspace] at mem
  omega

theorem Layout.input_safe (lay : Layout W B n d p) :
    Disjoint (rg B.source (n*d)) (workspace B n) := by
  refine Finset.disjoint_left.mpr fun a ha mem => ?_
  have h := Finset.disjoint_left.mp lay.inputFree ha
  have h' := Finset.disjoint_left.mp lay.sort.pack.separate ha
  simp only [workspace, Finset.mem_union] at mem h
  tauto

theorem Layout.payload (lay : Layout W B n d d) : PayloadLayout W B B.source n d :=
  ⟨⟨lay.sort.pack.sourceHigh, lay.sort.pack.sourceEnd⟩, lay.input_safe, lay.separate⟩

theorem Layout.gather (lay : Layout W B n d p) (pay : PayloadLayout W B src n p)
    (len : k ≤ n) : GatherLayout W src B.ids B.dest n k p := by
  have short := Nat.mul_le_mul_right p len
  have bound := lay.dest.bound
  have cap := lay.sort.output.bound
  have sub : rg B.ids k ⊆ workspace B n := (rg_mono len).trans Finset.subset_union_right
  exact ⟨pay.area, ⟨lay.sort.output.high, by omega⟩, ⟨lay.dest.high, by omega⟩,
    Disjoint.mono_right (rg_mono short) pay.separate,
    Disjoint.mono sub (rg_mono short) lay.destFree⟩

theorem Layout.select_reg (lay : Layout W B n d p) (fr : SameOutside (selectWrites B n) m v)
    (a : ℕ) (lo : 210 ≤ a) (hi : a < 256) : v a = m a := by
  have miss : a ∉ workspace B n := fun h => (lay.high h).not_ge hi.le
  rw [mem_workspace] at miss
  exact fr _ (by rw [mem_selectWrites, mem_workspace]; omega)

theorem PayloadLayout.select_table (fr : SameOutside (selectWrites B n) m v)
    (pay : PayloadLayout W B src n p) (table : Edge.TableAt m src Y) :
    Edge.TableAt v src Y := by
  intro i j
  have high := pay.area.high
  have miss := Finset.disjoint_left.mp pay.free (Edge.row_mem src i j)
  rw [mem_workspace] at miss
  exact (fr _ (by rw [mem_selectWrites, mem_workspace]; omega)).trans (table i j)

theorem Layout.packWidth (lay : Layout W B n d p) (hw : width n d w ≤ W.width) :
    PackRows.wordWidth w d ≤ (W.env 0).width ∧ Radix.PairFits W n :=
  PackRows.sortWidth_fits (PackRows.distinct_width lay.sort.pack ((width_eq n d w) ▸ hw))

#print axioms adjacent
#print axioms width
#print axioms writes
#print axioms Layout.adjacent_layout

end CVPRelease.DistinctRows
