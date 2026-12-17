import ExactCVP.ReleaseEmitPairsMemory

/-! # One physical signed addition, Euclidean division and output store -/

namespace CVPRelease.EmitPairs

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVP.IntegerAveraging Chronology
open Edge (Log Observed ExactRun loopLog)
open Chunks (Access blockLog indirect)

variable {W : Window} {m : Mem} {a b c n w : ℕ}

/-- A load always uses the old source word. The last store overwrites
the destination without using its previous content as an operand. -/
theorem average_exact {x y : ℤ}
    (al : 256 < a) (ah : a < W.hi) (bl : 256 < b) (bh : b < W.hi)
    (ch : c < W.hi) (two : m 21 = 2)
    (pa : m 32 = (a : ℤ)) (pb : m 33 = (b : ℤ)) (pc : m 31 = (c : ℤ))
    (ax : m a = x) (by' : m b = y)
    (hx : LinftySVP.Algorithm.bits x ≤ w) (hy : LinftySVP.Algorithm.bits y ≤ w)
    (sum : LinftySVP.Algorithm.bits (x+y) ≤ w+1)
    (mid : LinftySVP.Algorithm.bits ((x+y)/2) ≤ w)
    (wide : w+1 ≤ (W.env 0).width) :
    ∃ v, Trace W (block averageOps) m v 5 (insert c (rg 32 2)) (averageLog a b c x y) ∧
      v c = (x+y)/2 := by
  have ne : b ≠ 32 := by omega
  have wa := Middle.addrWidth ah.le
  have wb := Middle.addrWidth bh.le
  have wc := Middle.addrWidth ch.le
  have wt : LinftySVP.Algorithm.bits (2 : ℤ) ≤ (W.env 0).width :=
    address_word (i := 2) (by omega)
  have safe : safeBlock W averageOps m := by
    simp [averageOps, safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
      LinftySVP.Algorithm.Structured.Op.eval, operands, memoryAddresses, Finsupp.update_apply,
      pa, pb, pc, ne, ax, by', two, wa, wb, wc, wt]
    omega
  have put : writesIn (insert c (rg 32 2)) averageOps m := by
    simp [averageOps, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress,
      LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply, pc, mem_rg]
  have log : blockLog averageOps m = averageLog a b c x y := by
    simp [averageOps, blockLog, averageLog, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
      LinftySVP.Algorithm.Structured.Op.eval, indirect, Finsupp.update_apply, pa, pb, pc, ne,
      ax, by', two]
  refine ⟨_, Trace.ops averageOps safe put (by simp [averageOps, Named.Op.lower]) log rfl, ?_⟩
  simp [averageOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
    Finsupp.update_apply, pa, pb, pc, ne, ax, by', two]

structure RowArgs (a b c n : ℕ) (m : Mem) : Prop where
  one : m 20 = 1
  two : m 21 = 2
  dim : m 211 = (n : ℤ)
  left : m 27 = (a : ℤ)
  right : m 28 = (b : ℤ)
  out : m 29 = (c : ℤ)

/-- With k+1 words left, the three addresses all use column n-(k+1). -/
theorem column_exact (sp : RowSpace W a b c n) (arg : RowArgs a b c n m)
    (k : Fin n) (count : m 30 = ((k.val+1 : ℕ) : ℤ)) :
    ∃ v, Trace W (block columnOps) m v 5 innerRegs (List.replicate 5 none) ∧
      v 30 = (k.val : ℤ) ∧ v 32 = ((a+(forward k).val : ℕ) : ℤ) ∧
      v 33 = ((b+(forward k).val : ℕ) : ℤ) ∧ v 31 = ((c+(forward k).val : ℕ) : ℤ) := by
  have := sp.leftHigh
  have := sp.leftEnd
  have := sp.rightEnd
  have := sp.outEnd
  have off : (n : ℤ) - ((k.val : ℤ) + 1) = ((forward k).val : ℤ) := by
    simpa using offset k
  have width : LinftySVP.Algorithm.bits ((k.val : ℤ) + 1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have one : LinftySVP.Algorithm.bits 1 ≤ (W.env 0).width :=
    address_word (i := 1) (by omega)
  have safe : safeBlock W columnOps m := by
    simp [columnOps, safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
      LinftySVP.Algorithm.Structured.Op.eval, operands, memoryAddresses, Finsupp.update_apply,
      count, arg.one, arg.dim, arg.left, arg.right, arg.out, off, width, one]
    repeat' apply And.intro
    all_goals first | exact Middle.addrWidth (by omega) | omega
  have put : writesIn innerRegs columnOps m := by
    simp [columnOps, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress,
      mem_inner]
  refine ⟨_, Trace.ops columnOps safe put (by simp [columnOps, Named.Op.lower]) rfl rfl, ?_⟩
  simp [columnOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
    Finsupp.update_apply, count, arg.one, arg.dim, arg.left, arg.right, arg.out, off]

end CVPRelease.EmitPairs
