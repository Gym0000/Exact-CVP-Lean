import ExactCVP.ReleaseWindowTableBlocks

/-! # Paid transpose, full target, and ordered row append -/

namespace CVPRelease.WindowTable

open LinftySVP.Algorithm (Memory bits addressBits State Program run instructionCost space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open GramRebase (projected scale)
open Spec (Basis Coeff)
open WeightJoin (targetBase rowBase scoreBase precision)

open Edge (ExactRun)
open ColumnRAM (Args mem_gather gatherTicks gatherWrites)

variable {W : Window} {v u : Memory} {c m h p q N : ℕ}
    {M : Split.IntTable m h} {t : Column m} {Z : Split.IntTable N h}

def transWrites (q m h : ℕ) :=
  pointerRegs ∪ (gatherWrites q (m*h) ∪ gatherWrites (targetBase q m h) m)

def appendWrites (q m h N : ℕ) :=
  childRegs ∪ gatherWrites (rowBase q m h) (N*h)

theorem mem_trans {i : ℕ} : i ∈ transWrites q m h ↔
    (213 ≤ i ∧ i ≤ 216) ∨ i = 232 ∨ (20 ≤ i ∧ i < 24) ∨ i = 256 ∨
    (q ≤ i ∧ i < rowBase q m h) := by
  simp only [transWrites, pointerRegs, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, mem_gather, rowBase, targetBase]
  omega

theorem mem_append {i : ℕ} : i ∈ appendWrites q m h N ↔
    i = 214 ∨ i = 216 ∨ i = 213 ∨ i = 239 ∨ (20 ≤ i ∧ i < 24) ∨ i = 256 ∨
    (rowBase q m h ≤ i ∧ i < scoreBase q m h N) := by
  simp only [appendWrites, childRegs, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, mem_gather, scoreBase]
  omega

theorem chain {b : Memory} {t r : Text} {i j : ℕ} {E F : Finset ℕ}
    (first : ExactRun W t v b i E) (second : ExactRun W r b u j F) :
    ExactRun W (.seq t r) v u (i+j) (E ∪ F) :=
  (first.enlarge Finset.subset_union_left).seq (second.enlarge Finset.subset_union_right)

/-- The transpose is followed by a copy of exactly m projected target cells,
even for a zero-column matrix. -/
theorem transpose_exact (hp : 256 < p) (hq : q = p+m*h+m) (hh : h ≤ W.hi)
    (top : rowBase q m h ≤ W.hi) (args : Args p h m v) (zero : v 217 = 0)
    (dim : v 230 = ↑m) (mat : Edge.TableAt v p (fun j i => M i j))
    (rhs : Edge.RowAt v (p+m*h) t) (fm : Edge.FitsTable W.width M) (ft : Edge.Fits W.width t) :
    ∃ u, ExactRun W transposeText v u (5 + (gatherTicks (m*h) 7 + gatherTicks m 3))
      (transWrites q m h) ∧ u 232 = ↑q ∧ u 216 = ↑(targetBase q m h) ∧
      Edge.TableAt u q M ∧ Edge.RowAt u (targetBase q m h) t := by
  obtain ⟨b, init, ptr⟩ := pointer_exact hp hq hh top args zero
  have keep (i : ℕ) (hi : 256 < i) : b i = v i :=
    init.frame _ (by simp only [pointerRegs, Finset.mem_insert, Finset.mem_singleton]; omega)
  have ar : Args p h m b :=
    ⟨(init.frame 200 (by decide)).trans args.cols, (init.frame 204 (by decide)).trans args.rows,
      (init.frame 206 (by decide)).trans args.base⟩
  have src : Edge.TableAt b p (fun j i => M i j) :=
    fun j i => (keep _ (by omega)).trans (mat j i)
  unfold rowBase targetBase at top
  obtain ⟨d, first, table⟩ := matrix_exact hp (by rw [Nat.mul_comm h]; omega)
    (by omega) (by omega) hh ar ptr.dst ptr.len src fm
  have row : Edge.RowAt d (p+m*h) t := by
    intro i
    rw [first.frame _ (by rw [mem_gather]; omega), keep _ (by omega)]
    exact rhs i
  have mid (i : ℕ) (hi : 200 ≤ i) (lo : i < 256) : d i = b i :=
    first.frame i (by rw [mem_gather]; omega)
  have cnt := (mid 230 (by decide) (by decide)).trans ((init.frame 230 (by decide)).trans dim)
  have srcPtr := (mid 214 (by decide) (by decide)).trans ptr.fromTarget
  have dstPtr := (mid 216 (by decide) (by decide)).trans ptr.toTarget
  obtain ⟨u,last,out⟩ := copy_exact (r := 230) (by decide) (by omega)
    (by unfold targetBase; omega) (by unfold targetBase; omega) srcPtr dstPtr cnt row ft
  refine ⟨u, chain init (chain first last), ?_, ?_, ?_, out⟩
  · exact (last.frame 232 (by rw [mem_gather]; unfold targetBase; omega)).trans
      ((mid 232 (by decide) (by decide)).trans ptr.published)
  · exact (last.frame 216 (by rw [mem_gather]; unfold targetBase; omega)).trans dstPtr
  · intro i j
    have := Edge.flat_bound i j
    exact (last.frame _ (by rw [mem_gather]; unfold targetBase; omega)).trans (table i j)

/-- Copy flat words, and recover the same two ordered indices on readback. -/
theorem append_exact (hc : 256 < c) (sep : c + N*h ≤ q) (hh : h ≤ W.hi)
    (top : scoreBase q m h N ≤ W.hi) (hw : N.size ≤ W.width)
    (zero : v 217 = 0) (src : v 244 = ↑c) (dst : v 216 = ↑(targetBase q m h))
    (dim : v 230 = ↑m) (stride : v 231 = ↑h) (len : v 233 = ↑N)
    (data : Edge.TableAt v c Z) (fit : Edge.FitsTable W.width Z) :
    ∃ u, ExactRun W (.seq (block childOps) childrenText) v u (4 + gatherTicks (N*h) 3)
      (appendWrites q m h N) ∧ Edge.TableAt u (rowBase q m h) Z ∧
      u 239 = ↑(scoreBase q m h N) := by
  obtain ⟨b, init, left, right, count, stop⟩ :=
    child_exact hc sep hh top hw zero src dst dim stride len
  have table : Edge.TableAt b c Z := by
    intro i j
    exact (init.frame _ (by
      simp only [childRegs, Finset.mem_insert, Finset.mem_singleton]; omega)).trans (data i j)
  obtain ⟨u, path, out⟩ := copy_exact (r := 213) (W := W) (by decide) hc
    (by unfold rowBase targetBase; omega) top left right count (Edge.tableAt_iff_flat.mp table)
    (fun i => fit i.divNat i.modNat)
  exact ⟨u, chain init path, Edge.tableAt_iff_flat.mpr out,
    (path.frame _ (by rw [mem_gather]; unfold rowBase targetBase; omega)).trans stop⟩

#print axioms transpose_exact
#print axioms append_exact

end CVPRelease.WindowTable
