module

public import RSA.RAM.Lib.Compose.Trace

/-! Bridge the kernel judgement to sequential runs at a concrete placement. -/

public section

namespace RSA.RAM.Lib.Compose

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered.Main

@[expose] def layoutPtrs (src : List Buf) (dst tmp : ℕ) : List ℕ :=
  src.map Buf.p ++ [dst, tmp]

@[expose] def libraryWrites (dst len tmp cap : ℕ) : Finset ℕ :=
  temps ∪ rg dst len ∪ rg tmp cap

/-- The address hypotheses of `Local` at a particular window. -/
structure Placement (src : List Buf) (dst tmp cap len : ℕ) (w : Window) : Prop where
  ptrCount : (layoutPtrs src dst tmp).length ≤ 56
  dstHigh : 257 < dst
  tmpHigh : 257 < tmp
  dstTmp : apart dst len tmp cap
  srcApart : ∀ a ∈ src, 257 < a.p ∧ apart a.p a.xs.length dst len ∧ apart a.p a.xs.length tmp cap
  dstEnd : dst+len ≤ w.hi
  tmpEnd : tmp+cap ≤ w.hi
  srcEnd : ∀ a ∈ src, a.p+a.xs.length ≤ w.hi

namespace Placement

theorem disjoint_ptrs {src : List Buf} {dst tmp cap len : ℕ} {w : Window}
    (h : Placement src dst tmp cap len w) {n : ℕ} (count : n ≤ 56) :
    Disjoint (libraryWrites dst len tmp cap) (rg 200 n) := by
  have bankRange := rg_mono (p := 200) count
  have temp := temps_disjoint_ptrs.mono_right bankRange
  have dstHigh := h.dstHigh
  have tmpHigh := h.tmpHigh
  apply Finset.disjoint_left.mpr
  simp only [libraryWrites, Finset.mem_union, mem_rg]
  intro i hi hreg
  rcases hi with (ht | hd) | hs
  · exact Finset.disjoint_left.mp temp ht (mem_rg.mpr hreg)
  · omega
  · omega

theorem disjoint_src {src : List Buf} {dst tmp cap len : ℕ} {w : Window}
    (h : Placement src dst tmp cap len w) {a : Buf} (ha : a ∈ src) :
    Disjoint (libraryWrites dst len tmp cap) (rg a.p a.xs.length) := by
  obtain ⟨lo, dstSep, tmpSep⟩ := h.srcApart a ha
  exact Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨temps_disjoint_rg (by omega), (apart_disjoint dstSep).symm⟩,
      (apart_disjoint tmpSep).symm⟩

end Placement

theorem runLocal {t : Text} {src : List Buf} {dst tmp cap k wide : ℕ} {ys : List ℤ}
    {w : Window} {m : Memory} (h : Local t src dst tmp cap ys k wide)
    (place : Placement src dst tmp cap ys.length w) (word : wide ≤ w.width)
    (ptrs : PtrsAt m (layoutPtrs src dst tmp))
    (source : ∀ a ∈ src, WordsAt m a.p a.xs) :
    Runs w t m k (libraryWrites dst ys.length tmp cap) (fun u => WordsAt u dst ys) :=
  h place.ptrCount place.dstHigh place.tmpHigh place.dstTmp place.srcApart
    w place.dstEnd place.tmpEnd place.srcEnd word m ptrs source

theorem runKernel {α : Type} {inputs : α → List (List ℤ)} {output : α → List ℤ}
    {meter wordMeter : α → ℕ} (kernel : Kernel inputs output meter wordMeter) (x : α)
    {src : List Buf} {dst tmp : ℕ} {w : Window} {m : Memory}
    (shape : src.map Buf.xs = inputs x) (place : Placement src dst tmp kernel.cells (output x).length w)
    (word : kernel.kw * (wordMeter x+1)^2 ≤ w.width) (ptrs : PtrsAt m (layoutPtrs src dst tmp))
    (source : ∀ a ∈ src, WordsAt m a.p a.xs) :
    Runs w kernel.text m (kernel.kt * (meter x+1))
      (libraryWrites dst (output x).length tmp kernel.cells) (fun u => WordsAt u dst (output x)) :=
  runLocal (kernel.run x src dst tmp shape) place word ptrs source

/-- To fill `Kernel.run`, introduce only the placement, width and entry-memory facts. -/
theorem local_of_runs {t : Text} {src : List Buf} {dst tmp cap k wide : ℕ} {ys : List ℤ}
    (h : ∀ w, Placement src dst tmp cap ys.length w → wide ≤ w.width →
      ∀ m, PtrsAt m (layoutPtrs src dst tmp) → (∀ a ∈ src, WordsAt m a.p a.xs) →
      Runs w t m k (libraryWrites dst ys.length tmp cap) (fun u => WordsAt u dst ys)) :
    Local t src dst tmp cap ys k wide := by
  intro count dstHigh tmpHigh dstTmp srcApart w dstEnd tmpEnd srcEnd word m ptrs source
  exact h w ⟨count, dstHigh, tmpHigh, dstTmp, srcApart, dstEnd, tmpEnd, srcEnd⟩ word m ptrs source

end RSA.RAM.Lib.Compose
