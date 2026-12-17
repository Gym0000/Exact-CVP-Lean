import ExactCVP.ReleaseLabelMaterialImage

namespace CVPRelease.LabelMaterial

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)
open RSA.Machine.Primitives (coinFree)

variable {W : Window} {s z : Memory} {u r m n w : ℕ} {b : Bases}
  {A : IntTable u n} {h : Fin n → ℤ} {ids : Pairs r u}
  {C : Twice.Cleared m n}

def products (b : Bases) (r m : ℕ) := both b.mid b.delta (r*m)
def part (b : Bases) (m : ℕ) (i : Fin r) := both (b.mid+i.val*m) (b.delta+i.val*m) m
def productTemps := callTemps ∪ inner
def productWrites (b : Bases) (r m : ℕ) := scanWrites productTemps (products b r m)
def partWrites (b : Bases) (m : ℕ) (i : Fin r) := productTemps ∪ part b m i

/-- No buffer contents are assumed by the layout. Inputs can overlap.
Every output is separate from the other outputs and from every input. -/
structure Layout (W : Window) (b : Bases) (u r m n : ℕ) : Prop extends GatherLayout W b u r n where
  matrix : Buffer W b.matrix (m*n)
  target : Buffer W b.target m
  images : Duo W b.mid b.delta (r*m)
  matrixGather : Disjoint (rg b.matrix (m*n)) (gathered b r n)
  targetGather : Disjoint (rg b.target m) (gathered b r n)
  matrixProd : Disjoint (rg b.matrix (m*n)) (products b r m)
  targetProd : Disjoint (rg b.target m) (products b r m)
  rowsProd : Disjoint (rg b.rows (u*n)) (products b r m)
  shiftProd : Disjoint (rg b.shift n) (products b r m)
  pairsProd : Disjoint (rg b.ids (r*2)) (products b r m)
  gatherProd : Disjoint (gathered b r n) (products b r m)

/-- Extra descriptors and signed input words for the product pass. -/
structure Original (b : Bases) (C : Twice.Cleared m n) (s : Memory) : Prop where
  num : s 210 = (m : ℤ)
  base : s 212 = (b.matrix : ℤ)
  target : s 228 = (b.target : ℤ)
  mid : s 229 = (b.mid : ℤ)
  delta : s 230 = (b.delta : ℤ)
  data : TableAt s b.matrix C.matrix
  first : RowAt s b.target C.first

theorem Original.gather (c : Original b C s) (l : Layout W b u r m n)
    (fr : SameOutside (gatherWrites b r n) s z) : Original b C z :=
  ⟨(fr 210 (l.reg _ (by decide))).trans c.num, (fr 212 (l.reg _ (by decide))).trans c.base,
    (fr 228 (l.reg _ (by decide))).trans c.target, (fr 229 (l.reg _ (by decide))).trans c.mid,
    (fr 230 (l.reg _ (by decide))).trans c.delta,
    keepTable c.data (scan_disjoint l.matrix gather_low l.matrixGather) fr,
    keepRow c.first (scan_disjoint l.target gather_low l.targetGather) fr⟩

theorem mem_callTemps {a : ℕ} : a ∈ callTemps ↔
    (a = 200 ∨ a = 202 ∨ (20 ≤ a ∧ a < 30) ∨ a = 256) ∨ a = 213 ∨ a = 214 ∨ a = 216 := by
  simp only [callTemps, Finset.mem_union, MatVec.mem_scratch, descriptors, Finset.mem_insert,
    Finset.mem_singleton]

theorem product_low (a : ℕ) (ha : a ∈ productTemps) : a ≤ 256 := by
  rw [productTemps, Finset.mem_union, mem_callTemps, mem_inner] at ha
  omega

theorem Layout.fixed (l : Layout W b u r m n) (a : ℕ) (lo : 210 ≤ a) (hi : a ≤ 230)
    (h1 : a ≠ 213) (h2 : a ≠ 214) (h3 : a ≠ 216) : a ∉ productWrites b r m := by
  intro e
  rcases Finset.mem_union.mp e with e | e
  · simp only [Finset.mem_union, outer, Finset.mem_insert, Finset.mem_singleton,
      productTemps, mem_callTemps, mem_inner] at e
    omega
  · have := l.images.above e
    omega

theorem protect {a k : ℕ} (buf : Buffer W a k)
    (free : Disjoint (rg a k) (products b r m)) : Disjoint (rg a k) (productWrites b r m) :=
  scan_disjoint buf product_low free

theorem Original.keep (c : Original b C s) (l : Layout W b u r m n)
    (fr : SameOutside (productWrites b r m) s z) : Original b C z := by
  have eq (i : ℕ) (lo : 210 ≤ i) (hi : i ≤ 230) (h1 : i ≠ 213) (h2 : i ≠ 214) (h3 : i ≠ 216) :=
    fr i (l.fixed i lo hi h1 h2 h3)
  refine ⟨?_, ?_, ?_, ?_, ?_, keepTable c.data (protect l.matrix l.matrixProd) fr,
    keepRow c.first (protect l.target l.targetProd) fr⟩ <;>
    refine (eq _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans ?_
  · exact c.num
  · exact c.base
  · exact c.target
  · exact c.mid
  · exact c.delta

theorem Input.preserve (d : Input b A h ids s) (l : Layout W b u r m n)
    (fr : SameOutside (productWrites b r m) s z) : Input b A h ids z :=
  d.transport fr (fun a lo hi => l.fixed a lo (by omega)) (protect l.rows l.rowsProd)
    (protect l.shift l.shiftProd) (protect l.pairs l.pairsProd)

theorem Layout.plusFree (l : Layout W b u r m n) :
    Disjoint (rg b.plus (r*n)) (products b r m) :=
  l.gatherProd.mono_left (Finset.subset_union_left.trans Finset.subset_union_left)

theorem Layout.minusFree (l : Layout W b u r m n) :
    Disjoint (rg b.minus (r*n)) (products b r m) :=
  l.gatherProd.mono_left (Finset.subset_union_right.trans Finset.subset_union_left)

theorem Material.keep (d : Material b A h ids s) (l : Layout W b u r m n)
    (fr : SameOutside (productWrites b r m) s z) : Material b A h ids z :=
  ⟨d.input.preserve l fr,
    keepTable d.plus (protect l.dest.left l.plusFree) fr,
    keepTable d.minus (protect l.dest.right l.minusFree) fr,
    keepRow d.label (protect l.label (l.gatherProd.mono_left Finset.subset_union_right)) fr⟩

theorem part_sub (b : Bases) (m : ℕ) (i : Fin r) :
    partWrites b m i ⊆ productWrites b r m :=
  Finset.union_subset_union Finset.subset_union_right (both_sub _ _ _ i)

theorem Layout.part_reg (l : Layout W b u r m n) (i : Fin r) (a : ℕ)
    (lo : 231 ≤ a) (hi : a ≤ 233) : a ∉ partWrites b m i := by
  intro e
  rcases Finset.mem_union.mp e with e | e
  · rw [productTemps, Finset.mem_union, mem_callTemps, mem_inner] at e
    omega
  · have := (l.images.row i).above e
    omega

#print axioms Material.keep
#print axioms Original.keep

end CVPRelease.LabelMaterial
