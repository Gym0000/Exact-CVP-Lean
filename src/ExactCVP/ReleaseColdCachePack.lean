import ExactCVP.ReleaseColdCacheCode

/-! # Packing canonical columns into a disjoint allocation -/
namespace CVPRelease.ColdCache

open LinftySVP.Algorithm (bits addressBits Memory State Program run WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Spec (Basis cvpBits)
open GramScale (columns rhs)
open Edge (ExactRun RowAt TableAt)

variable {f m n p q i w : ℕ} {B : Basis m n} {t : Fin m → ℚ} {s u v : Memory}
variable {W : Window}

/-- The auxiliary register 43 is the exclusive end of the row target. -/
structure Opened (p q f m n : ℕ) (u : Memory) : Prop where
  saved : u 200 = (f : ℤ)
  next : u 213 = (f : ℤ)
  matrix : u 212 = (p : ℤ)
  rows : u 209 = (m : ℤ)
  cols : u 201 = (n : ℤ)
  count : u 40 = ((m*n : ℕ) : ℤ)
  last : u 43 = ((q+m : ℕ) : ℤ)

theorem open_exact (h : Input p q f B t s)
    (lay : CacheRAM.Layout W (residual f m n) f (chart f m n) m n) :
    ∃ u, ExactRun W (block openOps) s u 8 openWrites ∧ Opened p q f m n u := by
  have hm : addressBits m ≤ (W.env 0).width := address_word lay.dim
  have hn : addressBits n ≤ (W.env 0).width := address_word lay.count
  have a := h.matrixEnd
  have b := h.targetEnd
  have c := lay.qEnd
  have room := lay.room
  have hp : addressBits p ≤ (W.env 0).width := address_word (i := p) (by omega)
  have hq : addressBits q ≤ (W.env 0).width := address_word (i := q) (by omega)
  have hf : addressBits f ≤ (W.env 0).width := address_word (i := f) (by omega)
  have safe : safeBlock W openOps s := by
    simp [openOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, h.cursor, h.matrixPtr, h.targetPtr, h.rank,
      h.rows, hm, hn, hp, hq, hf]
    omega
  have wr : writesIn openWrites openOps s := by
    simp [openOps, writesIn, Named.Op.lower, writeAddress, openWrites]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_⟩
  constructor <;> simp [openOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    h.cursor, h.matrixPtr, h.targetPtr, h.rows, h.rank]

theorem open_high (fr : SameOutside openWrites s u) (j : ℕ) (hj : 257 ≤ j) : u j = s j :=
  fr j (by simp [openWrites]; omega)

/-- The transpose and target scans both count down, writing disjoint
intervals. In particular a zero rectangle leaves the target base at f. -/
theorem pack_exact (h : Input p q f B t s)
    (lay : CacheRAM.Layout W (residual f m n) f (chart f m n) m n)
    (cap : (cvpBits B t).length ≤ (W.env 0).width) :
    ∃ u, ExactRun W pack s u (packTicks m n) (packWrites f m n) ∧
      u 200 = (f : ℤ) ∧ u 213 = (residual f m n : ℤ) ∧
      GramRAM.Packed u f (columns B t) (rhs B t) := by
  have lp := h.matrixHigh
  have lq := h.targetHigh
  have hf := h.high
  have eq := residual_eq f m n
  have stop : residual f m n ≤ W.hi := lay.qEnd
  have small := (CacheRAM.wire_small B t).widen cap
  obtain ⟨a, start, regs⟩ := open_exact h lay
  have mat : TableAt a p (fun i j => columns B t j i) := by
    rw [← score_columns]
    exact fun i j => (open_high start.frame _ (by omega)).trans (h.matrix i j)
  obtain ⟨b, trans, next, cols⟩ := WarmClear.transpose_exact (W := W) (by omega)
    h.matrixEnd (by omega) lay.dim lay.count regs.matrix regs.count regs.rows regs.cols
    regs.next mat (fun i j => small.1 j i)
  have term := h.targetEnd
  have tgt : RowAt b q (rhs B t) := by
    rw [← score_rhs]
    intro i
    exact (trans.frame _ (by rw [WarmClear.mem_scan]; omega)).trans
      ((open_high start.frame _ (by omega)).trans (h.target i))
  have kept := WarmClear.scan_keep trans.frame (by omega)
  obtain ⟨u, copy, cursor, target⟩ := WarmClear.copy_exact (W := W) (e := r[43]) (r := r[209])
    (by omega) (by omega) (by omega) ((kept 43 (by decide) (by decide) (by decide)).trans regs.last)
    ((kept 209 (by decide) (by decide) (by decide)).trans regs.rows) (by decide) next tgt small.2
  have first : WarmClear.scanWrites f (f+n*m) ⊆ packWrites f m n := by
    intro i hi
    rw [WarmClear.mem_scan] at hi
    rw [mem_pack]
    omega
  have last : WarmClear.scanWrites (f+n*m) (f+n*m+m) ⊆ packWrites f m n := by
    intro i hi
    rw [WarmClear.mem_scan] at hi
    rw [mem_pack]
    omega
  have path := (start.enlarge (Finset.subset_union_left (s₂ := WarmClear.scanWrites f
    (residual f m n)))).seq ((trans.enlarge first).seq (copy.enlarge last))
  refine ⟨u, path, ?_, eq.symm ▸ cursor, GramRAM.packed_iff.mpr ⟨?_, target⟩⟩
  · exact (copy.frame 200 (by rw [WarmClear.mem_scan]; omega)).trans
      ((kept 200 (by decide) (by decide) (by decide)).trans regs.saved)
  · intro j i
    have := Edge.flat_bound j i
    exact (copy.frame _ (by rw [WarmClear.mem_scan]; omega)).trans (cols j i)

#print axioms open_exact
#print axioms pack_exact
end CVPRelease.ColdCache
