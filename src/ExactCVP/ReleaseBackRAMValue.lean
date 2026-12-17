import ExactCVP.ReleaseBackRAMRead
import ExactCVP.ReleaseBackRAMShift

/-! # The signed dot, loads and Euclidean rounding for a single row -/

namespace CVPRelease.BackRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table Vec Small Widths)
open Edge (Fits RowAt ExactRun Observed Log edgeWrites mem_edgeWrites)
open ScoreRAM (Traced)
open LinftySVP.Algorithm renaming Memory → Mem, bits → wordBits
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → opEval,
  writeAddress → writeAddr

variable {W : Window} {s y : Mem} {p : Ports} {n k w : ℕ}
  {A : Table n} {b o v : Vec n}

/-- All operands of the seven instructions come from the resident inputs
or the growth bounds. Division is total even when the diagonal is zero. -/
theorem round_exact (i : Fin n) (room : 256 < W.hi)
    (diag : s 23 = A i i) (target : s 24 = b i) (shift : s 21 = o i)
    (dot : s 22 = GramCore.dot (A i) v) (small : Small w A b o)
    (sizes : Widths (Backsolve.limit n w) A b o v i)
    (wide : Backsolve.limit n w ≤ (W.env 0).width) :
    ∃ y, Traced W (block roundOps) s y 7 edgeWrites [none,none,none,none,none,none,none] ∧
      y 22 = Backsolve.term A b o i v := by
  have ww := (width_bounds n w 0).1.trans wide
  have wd := (small.matrix i i).trans ww
  have wt := (small.target i).trans ww
  have ws := (small.shift i).trans ww
  have two : wordBits 2 ≤ (W.env 0).width := address_word (i := 2) (by omega)
  have rounded := sizes.rounded.trans wide
  unfold Backsolve.nearest at rounded
  have safe : safeBlock W roundOps s := by
    simp [roundOps, safeBlock, safeOp, Named.Op.lower, instr, opEval, operands,
      memoryAddresses, Finsupp.update_apply, diag, target, shift, dot, wd, wt, ws, two,
      sizes.dot.trans wide, sizes.diff.trans wide, sizes.twice.trans wide,
      sizes.top.trans wide, sizes.bottom.trans wide, rounded]
    omega
  have wr : writesIn edgeWrites roundOps s := by
    simp [roundOps, writesIn, Named.Op.lower, writeAddr, mem_edgeWrites]
  refine ⟨_, ⟨ExactRun.ofBlock roundOps safe wr, rfl,
    Observed.ops _ (by simp [roundOps, Named.Op.lower]) rfl⟩, ?_⟩
  simp [roundOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply, diag, target,
    shift, dot, Backsolve.term, Backsolve.nearest]

def valueLog (p : Ports) (A : Table n) (b o v : Vec n) (i : Fin n) : Log :=
  (ScoreRAM.dotLog (p.matrix+i.val*n) p.out (A i) v ++ readLog p i (A i i) (b i)) ++
  (shiftLog p i (o i) ++ [none,none,none,none,none,none,none])

theorem valueLog_length (p : Ports) (A : Table n) (b o v : Vec n) (i : Fin n) :
    (valueLog p A b o v i).length = valueTicks n := by
  simp only [valueLog, List.length_append, ScoreRAM.dotLog_length]
  rfl

/-- The vector bound just before the row with index i. -/
def capacity (n w j : ℕ) := (n-j)*Backsolve.step n w

theorem capacity_le (n w j : ℕ) : capacity n w j ≤ Backsolve.limit n w :=
  Nat.mul_le_mul_right _ (by omega)

/-- The two inputs to the inner loop are an actual matrix row and the
current output vector. It visits every coordinate, including the diagonal. -/
theorem value_exact (i : Fin n) (l : Layout W p n) (h : Input p k A b o s)
    (live : Live p n i.val s) (ptr : s 27 = ((p.matrix+i.val*n : ℕ) : ℤ))
    (cells : RowAt s p.out v) (small : Small w A b o)
    (fit : Fits (capacity n w (i.val+1)) v)
    (wide : width n w p.stride ≤ (W.env 0).width) :
    ∃ y, Traced W valueText s y (valueTicks n) edgeWrites (valueLog p A b o v i) ∧
      y 22 = Backsolve.term A b o i v := by
  obtain ⟨wl, lw, dw, sw⟩ := width_bounds n w p.stride
  have ww := wl.trans (lw.trans wide)
  have pair : Edge.EdgeInput (p.matrix+i.val*n) p.out (A i) v s :=
    ⟨ptr, live.ptr, live.dim, h.matrix i, cells⟩
  have hx : Fits (Backsolve.limit n w) (A i) := fun j => (small.matrix i j).trans wl
  have hv : Fits (Backsolve.limit n w) v := fun j => (fit j).trans (capacity_le ..)
  obtain ⟨a, dot, acc⟩ := ScoreRAM.dot_exact (l.row i) pair hx hv (dw.trans wide)
  have z : a 22 = GramCore.dot (A i) v := acc.trans (GramCore.dot_eq _ _).symm
  have sub : edgeWrites ⊆ writes p.out n := edge_sub.trans scratch_sub
  have ha := h.keep l (dot.frame.mono sub)
  have ca := live.keep dot.frame
  obtain ⟨d, read, diag, tgt, kept⟩ := read_exact i l ha ca.count
    ((dot.frame 27 (by decide)).trans ptr) ((small.matrix i i).trans ww)
    ((small.target i).trans ww) (sw.trans wide)
  have hd := ha.keep l (read.frame.mono sub)
  obtain ⟨u, choose, shift⟩ := shift_exact i l hd (ca.keep read.frame).count
    ((small.shift i).trans ww)
  have sizes := (Backsolve.invariant small i fit).2
  obtain ⟨y, round, val⟩ := round_exact (s := u) i l.room
    ((choose.frame 23 (by decide)).trans diag) ((choose.frame 24 (by decide)).trans tgt)
    shift ((choose.frame 22 (by decide)).trans (kept.trans z)) small sizes (lw.trans wide)
  exact ⟨y, (dot.seq read).seq ((choose.enlarge shift_sub).seq round), val⟩

#print axioms round_exact
#print axioms value_exact

end CVPRelease.BackRAM
