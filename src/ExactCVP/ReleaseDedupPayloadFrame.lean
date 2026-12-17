import ExactCVP.ReleaseDedupPayloadAdapter

/-! # The common frame of the supplied-width and scanning entries -/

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

/-- The optional scan also initializes the width descriptor. -/
def autoWrites (B : Bases) (dst r m k : ℕ) : Finset ℕ := insert 213 (writes B dst r m k)

/-- Both inputs and the two unused destination suffixes survive every prefix.
The position buffer belongs to selection workspace. Its suffix is additionally
framed on return by the selection theorem. -/
structure Preserved (B : Bases) (src dst r m k : ℕ) (s v : Mem) : Prop where
  frame : SameOutside (autoWrites B dst r m k) s v
  source : ∀ a ∈ rg B.source (r*m), v a = s a
  pairs : ∀ a ∈ rg src (r*2), v a = s a
  reg : ∀ a, 210 ≤ a → a < 256 → a ≠ 213 → a < 217 ∨ 220 ≤ a → v a = s a
  rowTail : ∀ j, k*m ≤ j → j < r*m → v (B.dest+j) = s (B.dest+j)
  pairTail : ∀ j, k*2 ≤ j → j < r*2 → v (dst+j) = s (dst+j)
  caller : ∀ a, 256 < a → a ∉ workspace B r → a ∉ rg B.dest (k*m) →
    a ∉ rg dst (k*2) → v a = s a

theorem preserved (lay : Layout W B src dst r m) (len : k ≤ r)
    (fr : SameOutside (autoWrites B dst r m k) s v) :
    Preserved B src dst r m k s v := by
  have sub := Nat.mul_le_mul_right m len
  have short := Nat.mul_le_mul_right 2 len
  have high := lay.rows.dest.high
  have hi := lay.out.high
  have same : ∀ a, 256 < a → a ∉ workspace B r → a ∉ rg B.dest (k*m) →
      a ∉ rg dst (k*2) → v a = s a := by
    intro a ha free other pair
    apply fr
    rw [autoWrites, Finset.mem_insert, mem_writes]
    simp [free, other, pair]
    omega
  refine ⟨fr, ?_, ?_, ?_, ?_, ?_, same⟩
  · intro a ha
    have := lay.rows.sort.pack.sourceHigh
    have := mem_rg.mp ha
    exact same a (by omega) (Finset.disjoint_left.mp lay.rows.input_safe ha)
      (fun h => Finset.disjoint_left.mp lay.rows.separate ha (rg_mono sub h))
      (fun h => Finset.disjoint_right.mp lay.dstSource ha (rg_mono short h))
  · intro a ha
    have := lay.pairs.high
    have := mem_rg.mp ha
    exact same a (by omega) (Finset.disjoint_left.mp lay.srcWork ha)
      (fun h => Finset.disjoint_left.mp lay.srcRows ha (rg_mono sub h))
      (fun h => Finset.disjoint_left.mp lay.srcDst ha (rg_mono short h))
  · intro a lo up ne ok
    have free : a ∉ workspace B r := fun h => (lay.rows.high h).not_ge (by omega)
    apply fr
    simp [autoWrites, mem_writes, free, mem_rg]
    omega
  · intro j hj bound
    have cell : B.dest+j ∈ rg B.dest (r*m) := mem_rg.mpr (by omega)
    exact same _ (by omega) (Finset.disjoint_right.mp lay.rows.destFree cell)
      (by rw [mem_rg]; omega)
      (fun h => Finset.disjoint_right.mp lay.dstRows cell (rg_mono short h))
  · intro j hj bound
    have cell : dst+j ∈ rg dst (r*2) := mem_rg.mpr (by omega)
    exact same _ (by omega) (Finset.disjoint_left.mp lay.dstWork cell)
      (fun h => Finset.disjoint_left.mp lay.dstRows cell (rg_mono sub h))
      (by rw [mem_rg]; omega)

theorem supplied_frame (lay : Layout W B src dst r m) (len : k ≤ r)
    (fr : SameOutside (writes B dst r m k) s v) :
    Preserved B src dst r m k s v ∧ v 213 = s 213 := by
  have hi := lay.out.high
  have high := lay.rows.dest.high
  have free : 213 ∉ workspace B r := fun h => (lay.rows.high h).not_ge (by decide)
  refine ⟨preserved lay len (fr.mono (Finset.subset_insert ..)), fr _ ?_⟩
  simp [mem_writes, free, mem_rg]
  omega

theorem Preserved.input (p : Preserved B src dst r m k s v)
    (h : Input B src dst w X Y s) (wide : v 213 = s 213) (ptr : v 217 = (B.dest : ℤ)) :
    Input B src dst w X Y v := by
  have a := h.args.rows.pack
  have reg := p.reg
  refine ⟨⟨⟨⟨?_, ?_, ?_, wide.trans a.exponent, ?_⟩, ?_, ?_, ptr⟩, ?_, ?_⟩,
    fun i j => (p.source _ (Edge.row_mem B.source i j)).trans (h.rows i j),
    fun i j => (p.pairs _ (Edge.row_mem src i j)).trans (h.pairs i j)⟩
  · exact (reg _ (by decide) (by decide) (by decide) (by decide)).trans a.source
  · exact (reg _ (by decide) (by decide) (by decide) (by decide)).trans a.rows
  · exact (reg _ (by decide) (by decide) (by decide) (by decide)).trans a.dim
  · exact (reg _ (by decide) (by decide) (by decide) (by decide)).trans a.dest
  · exact (reg _ (by decide) (by decide) (by decide) (by decide)).trans h.args.rows.marks
  · exact (reg _ (by decide) (by decide) (by decide) (by decide)).trans h.args.rows.ids
  · exact (reg _ (by decide) (by decide) (by decide) (by decide)).trans h.args.srcPtr
  · exact (reg _ (by decide) (by decide) (by decide) (by decide)).trans h.args.dstPtr

/-- No selection word or first destination word is borrowed as scratch
by the adapter, pair gather or restoration. -/
theorem second_frame (lay : Layout W B src dst r m) (len : k ≤ r)
    (fr : SameOutside (secondWrites dst k) s v) :
    (∀ a ∈ workspace B r, v a = s a) ∧
    (∀ a ∈ rg B.dest (r*m), v a = s a) := by
  have short := Nat.mul_le_mul_right 2 len
  have same (a : ℕ) (hi : 256 < a) (free : a ∉ rg dst (r*2)) : v a = s a := by
    rw [mem_rg] at free
    exact fr _ (by rw [mem_secondWrites, mem_rg]; omega)
  refine ⟨fun a ha => same a (lay.rows.high ha) (Finset.disjoint_right.mp lay.dstWork ha), ?_⟩
  intro a ha
  have := mem_rg.mp ha
  have := lay.rows.dest.high
  exact same a (by omega) (Finset.disjoint_right.mp lay.dstRows ha)

#print axioms Preserved.input
#print axioms preserved
#print axioms supplied_frame
#print axioms second_frame

end CVPRelease.DedupPayload
