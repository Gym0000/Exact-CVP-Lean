import ExactCVP.ReleaseGramRAMPacked

/-! # Prepare the suffix and advance the Gram descriptors -/

namespace CVPRelease.GramRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Column dot blend project)
open Edge (ExactRun Fits RowAt)
open LinftySVP.Algorithm renaming bits → ramBits, addressBits → addrBits, Memory → Mem,
  Program → Prog, State → RamState, run → ramRun
open GramCore (Data)
open Edge (TableAt FitsTable)
open GramCore (Table step)
open LinftySVP.Algorithm.Structured.Op renaming eval → opEval, instruction → opInstruction,
  writeAddress → opWriteAddress

variable {W : Window} {s u : Mem} {p q m n w k : ℕ} {A : Data m n} {t : Column m}
  {T : Table m n}

/-- At cut k the two pointers select column k, which is the target at n.
Only five ABI registers and the two packed arrays are live on entry. -/
structure Snapshot (p q : ℕ) (A : Data m n) (t : Column m) (T : Table m n)
    (k : ℕ) (s : Mem) : Prop where
  dim : s 210 = (m : ℤ)
  pivot : s 211 = ((p+k*m : ℕ) : ℤ)
  original : s 212 = ((q+k*m : ℕ) : ℤ)
  denom : s 214 = T.denom
  count : s 216 = ((n-k : ℕ) : ℤ)
  xs : Packed s q A t
  ys : Packed s p T.cols T.target

theorem Snapshot.control (h : Snapshot p q A t T k s) (lay : GramLayout W p q m n) :
    Snapshot p q A t T k (s.update ctl 1) := by
  have hc : ctl ∈ stageLocal := mem_stageLocal.mpr (.inr (.inr (.inr rfl)))
  have fr := (SameOutside.refl stageLocal s).update hc 1
  refine ⟨?_, ?_, ?_, ?_, ?_, h.xs.low lay.qLow fr, h.ys.low lay.pLow fr⟩ <;>
    simp [show ctl = 256 from rfl, Finsupp.update_apply, h.dim, h.pivot, h.original,
      h.denom, h.count]

theorem advance_exact (lay : DotLayout W p q m) (dim : s 210 = (m : ℤ))
    (pivot : s 211 = (p : ℤ)) (orig : s 212 = (q : ℤ)) :
    ∃ u, ExactRun W (block advanceOps) s u 2 {212,213} ∧
      u 212 = ((q+m : ℕ) : ℤ) ∧ u 213 = ((p+m : ℕ) : ℤ) := by
  have room := lay.rows.room
  have wp : addrBits p ≤ (W.env 0).width := address_word ((Nat.le_add_right ..).trans lay.pEnd)
  have wq : addrBits q ≤ (W.env 0).width := address_word ((Nat.le_add_right ..).trans lay.qEnd)
  have wm : addrBits m ≤ (W.env 0).width := address_word lay.dim
  have safe : safeBlock W advanceOps s := by
    simp [advanceOps, safeBlock, safeOp, Named.Op.lower, opInstruction, opEval, operands,
      memoryAddresses, Finsupp.update_apply, dim, pivot, orig, wp, wq, wm]
    omega
  have writes : writesIn {212,213} advanceOps s := by
    simp [advanceOps, writesIn, Named.Op.lower, opWriteAddress]
  refine ⟨_, ExactRun.ofBlock advanceOps safe writes, ?_, ?_⟩ <;>
    simp [advanceOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply, dim, pivot, orig]

theorem finish_exact {e : ℤ} (lay : BatchLayout W p q (p+m) m k)
    (dim : s 210 = (m : ℤ)) (pivot : s 211 = (p : ℤ)) (scale : s 215 = e)
    (count : s 216 = (k : ℤ)) (he : ramBits e ≤ (W.env 0).width) (pos : 0 < k) :
    ∃ u, ExactRun W (block finishOps) s u 4 {25,211,214,216} ∧
      u 211 = ((p+m : ℕ) : ℤ) ∧ u 214 = e ∧ u 216 = ((k-1 : ℕ) : ℤ) := by
  have room := lay.room
  have wp : addrBits p ≤ (W.env 0).width := address_word ((Nat.le_add_right ..).trans lay.pEnd)
  have wk : addrBits k ≤ (W.env 0).width := address_word lay.count
  have wm : addrBits m ≤ (W.env 0).width := address_word lay.dim
  have one : ramBits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W finishOps s := by
    simp [finishOps, safeBlock, safeOp, Named.Op.lower, opInstruction, opEval, operands,
      memoryAddresses, Finsupp.update_apply, dim, pivot, scale, count, wp, wk, wm, one, he]
    omega
  have writes : writesIn {25,211,214,216} finishOps s := by
    simp [finishOps, writesIn, Named.Op.lower, opWriteAddress]
  refine ⟨_, ExactRun.ofBlock finishOps safe writes, ?_, ?_, ?_⟩ <;>
    simp [finishOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply, dim,
      pivot, scale, count, Nat.cast_sub pos]

theorem prepare_batch (i : Fin n) (lay : GramLayout W p q m n)
    (input : Snapshot p q A t T i.val s) (hx : Small w A t) (hy : ScaleFits w T)
    (width : 3*w ≤ W.width) :
    ∃ a b, ExactRun W diagonalText s a (diagonalTicks m) stageLocal ∧
      ExactRun W (block advanceOps) a b 2 stageLocal ∧
      BatchInput (p+i.val*m) (q+(i.val+1)*m) (p+(i.val+1)*m)
        T.denom (dot (T.cols i) (A i)) (T.cols i)
        (remaining A t i) (remaining T.cols T.target i) b := by
  have entry : DotInput (p+i.val*m) (q+i.val*m) (T.cols i) (A i) s :=
    ⟨input.dim, input.pivot, input.original, input.ys.col i, input.xs.col i⟩
  obtain ⟨a, path, out⟩ := diagonal_exact (lay.diagonal i) entry (hy.2.1 i) (hx.1 i)
    (dot_fits (lay.diagonal i).dim (by omega))
  obtain ⟨b, adv, orig, res⟩ := advance_exact (lay.diagonal i)
    out.input.dim out.input.pivot out.input.original
  have incl : ({212,213} : Finset ℕ) ⊆ stageLocal := by
    intro x h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rw [mem_stageLocal]
    omega
  have fr := (path.frame.mono diagonal_sub).trans (adv.frame.mono incl)
  have keep (j : ℕ) (lo : 210 ≤ j) (hi : j ≤ 219) (a1 : j ≠ 215)
      (a2 : j ≠ 212) (a3 : j ≠ 213) : b j = s j :=
    (adv.frame j (by simp [a2,a3])).trans (out.kept j lo hi a1)
  have ys := input.ys.low lay.pLow fr
  refine ⟨a, b, path.enlarge diagonal_sub, adv.enlarge incl,
    ⟨(adv.frame 210 (by simp)).trans out.input.dim, (adv.frame 211 (by simp)).trans out.input.pivot,
      (keep 214 (by decide) (by decide) (by decide) (by decide) (by decide)).trans input.denom,
      (adv.frame 215 (by simp)).trans out.scale,
      (keep 216 (by decide) (by decide) (by decide) (by decide) (by decide)).trans input.count,
      ys.col i, (input.xs.low lay.qLow fr).rest i, ys.rest i⟩, ?_, ?_⟩
  · rw [Nat.succ_mul, ← Nat.add_assoc]
    exact orig
  · rw [Nat.succ_mul, ← Nat.add_assoc]
    exact res

#print axioms prepare_batch

end CVPRelease.GramRAM
