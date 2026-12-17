import ExactCVP.ReleaseEmitPairsTrace

/-! # Input protection, individual output rows and operand budgets -/

namespace CVPRelease.EmitPairs

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVP.IntegerAveraging Chronology
open Edge (Log Observed ExactRun loopLog)
open Chunks (Access blockLog indirect)

variable {W : Window} {p : Bases} {u n h D w b a : ℕ} {m v : Mem}
  {X : Fin u → Vec n} {R : Fin u → ℕ} {hs : List (Hit u)}

def innerRegs := rg 30 4 ∪ ({256} : Finset ℕ)
def loopRegs := rg 23 11 ∪ ({256} : Finset ℕ)
def rowWrites (c n : ℕ) := innerRegs ∪ rg c n
def hitWrites (p : Bases) (n i : ℕ) :=
  loopRegs ∪ (rg (p.outX+i*n) n ∪ {p.outR+i})
def loopWrites (p : Bases) (n h : ℕ) := loopRegs ∪ outputs p n h

theorem mem_inner : a ∈ innerRegs ↔ (30 ≤ a ∧ a < 34) ∨ a = 256 := by
  simp only [innerRegs, Finset.mem_union, mem_rg, Finset.mem_singleton]

theorem mem_loop : a ∈ loopRegs ↔ (23 ≤ a ∧ a < 34) ∨ a = 256 := by
  simp only [loopRegs, Finset.mem_union, mem_rg, Finset.mem_singleton]

theorem mem_regs : a ∈ regs ↔ (20 ≤ a ∧ a < 34) ∨ a = 256 := by
  simp only [regs, Finset.mem_union, mem_rg, Finset.mem_singleton]

theorem mem_sources : a ∈ sources p u n h ↔
    (p.x ≤ a ∧ a < p.x+u*n) ∨ (p.r ≤ a ∧ a < p.r+u) ∨
    (p.hits ≤ a ∧ a < p.hits+3*h) := by
  simp only [sources, Finset.mem_union, mem_rg, or_assoc]

theorem mem_outputs : a ∈ outputs p n h ↔
    (p.outX ≤ a ∧ a < p.outX+h*n) ∨ (p.outR ≤ a ∧ a < p.outR+h) := by
  simp only [outputs, Finset.mem_union, mem_rg]

theorem loop_sub : loopWrites p n h ⊆ writes p n h :=
  Finset.union_subset_union (by decide : loopRegs ⊆ regs) (Finset.Subset.refl _)

theorem out_row (p : Bases) (n : ℕ) (i : Fin h) :
    rg (p.outX+i.val*n) n ⊆ rg p.outX (h*n) :=
  rg_subset (Nat.le_add_right ..) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (Edge.row_end i n) _)

theorem out_route (p : Bases) (i : Fin h) : p.outR+i.val ∈ rg p.outR h :=
  mem_rg.mpr ⟨Nat.le_add_right .., Nat.add_lt_add_left i.isLt _⟩

theorem hit_sub (p : Bases) (n : ℕ) (i : Fin h) :
    hitWrites p n i.val ⊆ loopWrites p n h :=
  Finset.union_subset_union (Finset.Subset.refl _) (Finset.union_subset_union
    (out_row p n i) (Finset.singleton_subset_iff.mpr (out_route p i)))

theorem row_sub (p : Bases) (n i : ℕ) : rowWrites (p.outX+i*n) n ⊆ hitWrites p n i :=
  Finset.union_subset_union (by decide : innerRegs ⊆ loopRegs) Finset.subset_union_left

theorem Layout.room (lay : Layout W p u n h) : 256 < W.hi :=
  lay.rHigh.trans_le ((Nat.le_add_right ..).trans lay.rEnd)

theorem Layout.count (lay : Layout W p u n h) : h ≤ W.hi :=
  (Nat.le_add_left ..).trans lay.outREnd

theorem Layout.ids (lay : Layout W p u n h) : u ≤ W.hi :=
  (Nat.le_add_left ..).trans lay.rEnd

theorem Layout.src (lay : Layout W p u n h) (ha : a ∈ sources p u n h) :
    256 < a ∧ a < W.hi := by
  have := lay.xHigh
  have := lay.rHigh
  have := lay.hitsHigh
  have := lay.xEnd
  have := lay.rEnd
  have := lay.hitsEnd
  rw [mem_sources] at ha
  omega

theorem Layout.dst (lay : Layout W p u n h) (ha : a ∈ outputs p n h) :
    256 < a ∧ a < W.hi := by
  have := lay.outXHigh
  have := lay.outRHigh
  have := lay.outXEnd
  have := lay.outREnd
  rw [mem_outputs] at ha
  omega

theorem Layout.reg (lay : Layout W p u n h) (lo : 34 ≤ a) (hi : a < 256) :
    a ∉ writes p n h := by
  rw [writes, Finset.mem_union, mem_regs]
  rintro (r | d)
  · omega
  · exact (by have := (lay.dst d).1; omega)

theorem Layout.protected (lay : Layout W p u n h) (ha : a ∈ sources p u n h) :
    a ∉ writes p n h := by
  have high := (lay.src ha).1
  have free := Finset.disjoint_left.mp lay.separate ha
  rw [writes, Finset.mem_union, mem_regs]
  exact not_or.mpr ⟨by omega, free⟩

theorem Input.keep (data : Input p X R hs D m) (lay : Layout W p u n hs.length)
    (fr : SameOutside (writes p n hs.length) m v) : Input p X R hs D v := by
  have reg (i : ℕ) (lo : 34 ≤ i) (hi : i < 256) := fr i (lay.reg lo hi)
  refine ⟨⟨(reg 210 (by decide) (by decide)).trans data.args.size,
    (reg 211 (by decide) (by decide)).trans data.args.dim,
    (reg 212 (by decide) (by decide)).trans data.args.count,
    (reg 213 (by decide) (by decide)).trans data.args.x,
    (reg 214 (by decide) (by decide)).trans data.args.r,
    (reg 215 (by decide) (by decide)).trans data.args.hits,
    (reg 216 (by decide) (by decide)).trans data.args.divisor,
    (reg 217 (by decide) (by decide)).trans data.args.outX,
    (reg 218 (by decide) (by decide)).trans data.args.outR⟩, ?_, ?_, ?_⟩
  · intro i j
    exact (fr _ (lay.protected (Finset.mem_union_left _
      (Finset.mem_union_left _ (Edge.row_mem p.x i j))))).trans (data.table i j)
  · intro i
    exact (fr _ (lay.protected (mem_sources.mpr (Or.inr (Or.inl
      ⟨Nat.le_add_right .., Nat.add_lt_add_left i.isLt _⟩))))).trans (data.paths i)
  · apply wordsAt_frame data.triples fr
    rw [Middle.words_length]
    exact Finset.disjoint_right.mpr fun _ ha => lay.protected (Finset.mem_union_right _ ha)

theorem Input.read (data : Input p X R hs D m) (i : Fin hs.length) :
    Middle.Triple m (p.hits+3*i.val) (hs.get i) :=
  Burst.get_hit (hs := hs) data.triples i.isLt

/-- The constants are initialized once and remain live across both loops. -/
structure Constants (m : Mem) : Prop where
  one : m 20 = 1
  two : m 21 = 2
  three : m 22 = 3

theorem Constants.keep (c : Constants m) (lay : Layout W p u n h)
    (fr : SameOutside (loopWrites p n h) m v) : Constants v := by
  have reg (i : ℕ) (hi : i < 23) : v i = m i := by
    apply fr
    rw [loopWrites, Finset.mem_union, mem_loop]
    rintro (r | d)
    · omega
    · have := (lay.dst d).1
      omega
  exact ⟨(reg 20 (by decide)).trans c.one, (reg 21 (by decide)).trans c.two,
    (reg 22 (by decide)).trans c.three⟩

/-- All three row addresses may be at the exclusive end for a zero stride. -/
structure RowSpace (W : Window) (a b c n : ℕ) : Prop where
  leftHigh : 256 < a
  rightHigh : 256 < b
  outHigh : 256 < c
  leftEnd : a+n ≤ W.hi
  rightEnd : b+n ≤ W.hi
  outEnd : c+n ≤ W.hi
  leftFree : Disjoint (rg a n) (rg c n)
  rightFree : Disjoint (rg b n) (rg c n)

theorem Layout.rowSpace (lay : Layout W p u n h) (i : Fin h) (l r : Fin u) :
    RowSpace W (p.x+l.val*n) (p.x+r.val*n) (p.outX+i.val*n) n := by
  have endX (t : Fin u) : p.x+t.val*n+n ≤ p.x+u*n := by
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (Edge.row_end t n) _
  have free (t : Fin u) : Disjoint (rg (p.x+t.val*n) n) (rg (p.outX+i.val*n) n) := by
    apply lay.separate.mono _ ((out_row p n i).trans Finset.subset_union_left)
    exact ((rg_subset (Nat.le_add_right ..) (endX t)).trans
      Finset.subset_union_left).trans Finset.subset_union_left
  refine ⟨lay.xHigh.trans_le (Nat.le_add_right ..), lay.xHigh.trans_le (Nat.le_add_right ..),
    lay.outXHigh.trans_le (Nat.le_add_right ..), (endX l).trans lay.xEnd, (endX r).trans lay.xEnd,
    ?_, free l, free r⟩
  rw [Nat.add_assoc]
  exact (Nat.add_le_add_left (Edge.row_end i n) _).trans lay.outXEnd

theorem budget (wide : payload w b D ≤ W.width) :
    w + 1 ≤ (W.env 0).width ∧ b ≤ (W.env 0).width ∧ D.size ≤ (W.env 0).width := by
  simp only [payload_eq, max_le_iff] at wide
  simp only [Window.env]
  omega

theorem Widths.outputs {t : Hit u} (fit : Widths w b X R) (D : ℕ) :
    Edge.Fits w (pair X t) ∧ (route R D t).size ≤ b :=
  ⟨(fit.edge t).average.size, (Nat.size_le_size (Nat.div_le_self ..)).trans (fit.path _)⟩

end CVPRelease.EmitPairs
