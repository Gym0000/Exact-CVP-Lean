import ExactCVP.ReleaseWindowTableCode

/-! # Paid rectangle and vector transfers with separate destinations -/

namespace CVPRelease.WindowTable

open LinftySVP.Algorithm (Memory bits addressBits State Program run instructionCost space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open GramRebase (projected scale)
open Spec (Basis Coeff)
open WeightJoin (targetBase rowBase scoreBase precision)

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open ColumnRAM (Args Live Addresses Trace work matrixOps targetOps gatherWrites gatherTicks
  mem_gather sourceOffset env_width)
open Edge (ExactRun)

variable {W : Window} {v u : Memory} {m h p q d : ℕ}

/-- The destination may skip an entire vector of length m after the source.
The division is reached only for a live index, which implies h > 0. -/
theorem address_trace (i : Fin (m*h)) (room : 256 < W.hi)
    (hm : m ≤ W.hi) (hh : h ≤ W.hi) (endp : p+h*m ≤ W.hi) (endq : q+m*h ≤ W.hi)
    (args : Args p h m v) (ptr : v 215 = ↑q) (live : Live v (i.val+1)) :
    ∃ u, Trace W (block matrixOps) v u 7 work ∧ Live u i.val ∧
      Addresses u (p+sourceOffset i) (q+i.val) := by
  obtain ⟨_, div, rem⟩ := ColumnRAM.decode i
  have src : i.modNat.val*m + i.divNat.val < h*m := ColumnRAM.source_bound i
  have wm : addressBits m ≤ (W.env 0).width := address_word hm
  have wh : addressBits h ≤ (W.env 0).width := address_word hh
  have wp : addressBits p ≤ (W.env 0).width := address_word (i := p) (by omega)
  have wq : addressBits q ≤ (W.env 0).width := address_word (i := q) (by omega)
  have wk : addressBits i.val ≤ (W.env 0).width := address_word (i := i.val) (by omega)
  have wc : bits ((i.val : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wd : bits ((i.val : ℤ) / h) ≤ (W.env 0).width := by
    rw [div]
    exact address_word (i.divNat.isLt.le.trans hm)
  have wr : bits ((i.val : ℤ) % h) ≤ (W.env 0).width := by
    rw [rem]
    exact address_word (i.modNat.isLt.le.trans hh)
  have wx : bits ((i.val : ℤ) % h * m) ≤ (W.env 0).width := by
    rw [rem, ← Nat.cast_mul]
    exact address_word (by omega)
  have ws : bits ((i.val : ℤ) % h * m + (i.val : ℤ) / h) ≤ (W.env 0).width := by
    rw [rem, div, ← Nat.cast_mul, ← Nat.cast_add]
    exact address_word (by omega)
  have safe : safeBlock W matrixOps v := by
    simp [matrixOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, args.cols, args.rows, args.base, ptr,
      live.one, live.count, wm, wh, wp, wq, wk, wc, wd, wr, wx, ws]
    omega
  have written : writesIn work matrixOps v := by
    simp [matrixOps, writesIn, Named.Op.lower, writeAddress, ColumnRAM.mem_work]
  refine ⟨_, Trace.ofBlock _ safe written, ⟨?_,?_⟩, ⟨?_,?_⟩⟩ <;>
    simp [matrixOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      args.cols, args.rows, args.base, ptr, live.one, live.count, sourceOffset]

/-- Gather all signed entries from a column array, in row order. -/
theorem matrix_exact {M : Split.IntTable m h} (hp : 256 < p) (sep : p+h*m ≤ q)
    (top : q+m*h ≤ W.hi) (hm : m ≤ W.hi) (hh : h ≤ W.hi)
    (args : Args p h m v) (ptr : v 215 = ↑q) (len : v 213 = ↑(m*h))
    (src : Edge.TableAt v p (fun j i => M i j)) (fits : Edge.FitsTable W.width M) :
    ∃ u, ExactRun W matrixText v u (gatherTicks (m*h) 7) (gatherWrites q (m*h)) ∧
      Edge.TableAt u q M := by
  have ix : ColumnRAM.Indexes W matrixOps v q (fun i : Fin (m*h) => M i.divNat i.modNat)
      (fun i => p + sourceOffset i) := by
    intro i a fr live
    have ar : Args p h m a :=
      ⟨(fr 200 (by rw [mem_gather]; omega)).trans args.cols,
       (fr 204 (by rw [mem_gather]; omega)).trans args.rows,
       (fr 206 (by rw [mem_gather]; omega)).trans args.base⟩
    have dst := (fr 215 (by rw [mem_gather]; omega)).trans ptr
    obtain ⟨b, path, step, loc⟩ := address_trace i (by omega) hm hh (by omega) top ar dst live
    have := ColumnRAM.source_bound i
    dsimp only
    refine ⟨b, path, step, loc, by omega, ?_, (fits _ _).trans (env_width _)⟩
    rw [path.frame _ (by rw [ColumnRAM.mem_work]; omega), fr _ (by rw [mem_gather]; omega)]
    simpa only [Nat.add_assoc, sourceOffset] using src i.modNat i.divNat
  obtain ⟨u, t, out⟩ := ColumnRAM.gather_trace (r := 213) (by omega) top (by decide) len ix
  exact ⟨u, t.toExactRun, Edge.tableAt_iff_flat.mpr out⟩

/-- The common copy loop has no positive-length requirement. -/
theorem copy_exact {r : Fin 256} {x : Fin d → ℤ} (hr : 20 < r.val)
    (hp : 256 < p) (sep : p+d ≤ q) (top : q+d ≤ W.hi)
    (src : v 214 = ↑p) (dst : v 216 = ↑q) (len : v r.val = ↑d)
    (data : Edge.RowAt v p x) (fits : Edge.Fits W.width x) :
    ∃ u, ExactRun W (ColumnRAM.gather r targetOps) v u (gatherTicks d 3)
      (gatherWrites q d) ∧ Edge.RowAt u q x := by
  have ix : ColumnRAM.Indexes W targetOps v q x (fun i => p+i.val) := by
    intro i a fr live
    have left := (fr 214 (by rw [mem_gather]; omega)).trans src
    have right := (fr 216 (by rw [mem_gather]; omega)).trans dst
    obtain ⟨b, path, step, loc⟩ :=
      ColumnRAM.target_trace i (W := W) (by omega) (by omega) top left right live
    dsimp only
    refine ⟨b, path, step, loc, by omega, ?_, (fits i).trans (env_width _)⟩
    rw [path.frame _ (by rw [ColumnRAM.mem_work]; omega), fr _ (by rw [mem_gather]; omega)]
    exact data i
  obtain ⟨u, t, out⟩ := ColumnRAM.gather_trace (by omega) top hr len ix
  exact ⟨u, t.toExactRun, out⟩

#print axioms address_trace
#print axioms matrix_exact
#print axioms copy_exact

end CVPRelease.WindowTable
