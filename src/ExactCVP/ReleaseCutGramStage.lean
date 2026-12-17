import ExactCVP.ReleaseCutGramCode

/-!
# One visit of the outer loop

We identify the last block of a certified stage by determinism. This
makes the value of register 25 available even on the first visit, with
arbitrary incoming scratch and destination contents.
-/

namespace CVPRelease.CutGram

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Column Data Table)
open GramRAM
open Edge (ExactRun)
open LinftySVP.Algorithm renaming bits → ramBits, addressBits → addrBits, Memory → Mem, State → RamState
open LinftySVP.Algorithm.Structured.Op renaming eval → opEval, instruction → opInstruction,
  writeAddress → opWriteAddress

variable {W : Window} {s u : Mem} {p q m n w k l : ℕ}
  {A : Data m n} {t : Column m} {T : Table m n}

private theorem steps_memory {b : Text} {v : Mem}
    (h : Steps W b s u k) (g : Steps W b s v k) : u = v := by
  let z : RamState := ⟨0, s, false, 0, 0⟩
  let P := code b 0
  obtain ⟨x, hx, _, _, fx⟩ := h z rfl
  obtain ⟨y, hy, _, _, fy⟩ := g z rfl
  have eq := (fx P rfl (At.self P) _ le_rfl).run.symm.trans
    (fy P rfl (At.self P) _ le_rfl).run
  have same : x = y := by
    apply (PMF.mem_support_pure_iff _ _).mp
    rw [← eq, PMF.mem_support_pure_iff]
  exact hx.symm.trans (same.symm ▸ hy : x.mem = v)

/-- The one left by the existing last four instructions is a usable operand. -/
theorem stage_one (i : Fin n) (lay : GramLayout W p q m n)
    (input : Snapshot p q A t T i.val s) (hx : Small w A t) (hy : ScaleFits w T)
    (width : 3*w ≤ W.width)
    (path : Steps W stageText s u (stageTicks m (n-i.val))) : u 25 = 1 := by
  obtain ⟨a, b, first, second, ready⟩ := prepare_batch i lay input hx hy width
  have he := dot_bits (hy.2.1 i) (hx.1 i)
  obtain ⟨c, batch, out⟩ := batch_exact (lay.batch i) ready hy.1 he
    (hy.2.1 i) (hx.rest i) (hy.2.rest i) width
  have room := lay.room
  have dim := lay.diagonal i
  have wp : ramBits ((p : ℤ)+i.val*m) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add]
    exact address_word ((Nat.le_add_right ..).trans dim.pEnd)
  have wn : ramBits ((n : ℤ)-i.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_sub i.isLt.le]
    exact address_word ((Nat.sub_le ..).trans lay.count)
  have wm : addrBits m ≤ (W.env 0).width := address_word dim.dim
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have we := he.trans (dot_fits dim.dim (W := W) (by omega))
  have safe : safeBlock W finishOps c := by
    simp [finishOps, safeBlock, safeOp, Named.Op.lower, opInstruction, opEval, operands,
      memoryAddresses, Finsupp.update_apply, out.output.dim, out.output.pivot, out.output.scale,
      out.output.count, wp, wn, wm, one, we]
    omega
  have all := first.steps.seq (second.steps.seq (batch.steps.seq (Steps.block finishOps safe)))
  rw [steps_memory path all]
  simp [finishOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply]

theorem decrement_exact (room : 256 < W.hi) (hl : l+1 ≤ W.hi)
    (num : s 217 = ((l+1 : ℕ) : ℤ)) (one : s 25 = 1) :
    ∃ u, ExactRun W (block decrement) s u 1 {217} ∧ u 217 = (l : ℤ) := by
  have wc : ramBits ((l : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word hl
  have w1 : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W decrement s := by
    simp [decrement, safeBlock, safeOp, Named.Op.lower, opInstruction, operands,
      memoryAddresses, one, num, wc, w1]
    omega
  have dest : writesIn {217} decrement s := by
    simp [decrement, writesIn, Named.Op.lower, opWriteAddress]
  refine ⟨_, ExactRun.ofBlock decrement safe dest, ?_⟩
  simp [decrement, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply, num, one]

/-- Changing only the visit counter preserves all Gram descriptors and rows. -/
theorem keep_snapshot (lay : GramLayout W p q m n) (h : Snapshot p q A t T k s)
    (fr : SameOutside {217} s u) : Snapshot p q A t T k u := by
  have hp := lay.pLow
  have hq := lay.qLow
  refine ⟨(fr _ (by simp)).trans h.dim, (fr _ (by simp)).trans h.pivot,
    (fr _ (by simp)).trans h.original, (fr _ (by simp)).trans h.denom,
    (fr _ (by simp)).trans h.count, ?_, ?_⟩
  · exact fun j hj r => (fr _ (by rw [Finset.mem_singleton]; omega)).trans (h.xs j hj r)
  · exact fun j hj r => (fr _ (by rw [Finset.mem_singleton]; omega)).trans (h.ys j hj r)

/-- At pivot i the batch still visits n-i rows. The separate countdown
may be strictly smaller, even when it is one. -/
theorem body_exact (lay : GramLayout W p q m n) (wide : AtCuts W A t)
    (i : Fin n) (le : i.val+(l+1) ≤ n)
    (input : Snapshot p q A t (GramCore.run A t i.val) i.val s)
    (num : s 217 = ((l+1 : ℕ) : ℤ)) :
    ∃ u, ExactRun W body s u (stageTicks m (n-i.val)+1) (loopWrites p m n) ∧
      Snapshot p q A t (GramCore.run A t (i.val+1)) (i.val+1) u ∧ u 217 = (l : ℤ) := by
  obtain ⟨w, hx, hy, width⟩ := wide i
  obtain ⟨a, path, out⟩ := stage_exact i lay input hx hy width
  have one := stage_one i lay input hx hy width path.steps
  have hp := lay.pLow
  have keep : a 217 = s 217 := path.frame _ (by
    rw [stageWrites, Finset.mem_union, mem_stageLocal, mem_rg]
    omega)
  obtain ⟨u, dec, count⟩ := decrement_exact lay.room
    ((Nat.le_of_add_left_le le).trans lay.count) (keep.trans num) one
  have sub := Finset.Subset.trans (stage_sub_gram p m i) (Finset.subset_insert 217 _)
  have last : ({217} : Finset ℕ) ⊆ loopWrites p m n :=
    Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..)
  rw [GramCore.run_succ]
  exact ⟨u, (path.enlarge sub).seq (dec.enlarge last), keep_snapshot lay out dec.frame, count⟩

#print axioms stage_one
#print axioms decrement_exact
#print axioms body_exact
end CVPRelease.CutGram
