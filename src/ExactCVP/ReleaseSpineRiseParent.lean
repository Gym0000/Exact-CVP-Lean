import ExactCVP.ReleaseSpineRiseCurrent

/-! # The optional earlier record. Only fields 1, 2 and 3 can be addressed. -/

namespace CVPRelease.SpineRise

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open PickScan (Fraction power)
open Spine (Frame plan)
open SpineRAM (top record actual Stored)
open LinftySVP.Algorithm.Structured.Op renaming eval → opEval, instruction → opInstr,
  writeAddress → opWrite
variable {n b i j d lo hi : ℕ} {u v w : Memory} {p q : Fraction} {W : Window}
  {sq : Fin n → ℚ} {s : ℚ} {f g : Frame n} {fs : List (Frame n)}

def armWrites : Finset ℕ := insert 26 scaleWrites

theorem arm_sub : armWrites ⊆ writes := by decide

theorem Loaded.keep (h : Loaded d j f p u) (fr : SameOutside armWrites u v) :
    Loaded d j f p v :=
  ⟨⟨(fr _ (by decide)).trans h.rank, (fr _ (by decide)).trans h.ptr,
    (fr _ (by decide)).trans h.count⟩,
    (fr _ (by decide)).trans h.start, (fr _ (by decide)).trans h.num,
    (fr _ (by decide)).trans h.den, (fr _ (by decide)).trans h.index,
    (fr _ (by decide)).trans h.cut, (fr _ (by decide)).trans h.flag, (fr _ (by decide)).trans h.cols⟩

theorem seek_path (h : Room W n b) (limit : top d (j+1) ≤ W.hi)
    (rd : Primed d n (j+1) u) :
    Exec W lo hi {26} (block seekOps) u 2 (fun v => v 26 = ((top d j + 1 : ℕ) : ℤ)) := by
  have reg := h.reg
  have w6 : bits 6 ≤ (W.env 0).width := address_word (i := 6) (by omega)
  have w1 := WarmTargets.one_width W
  have wp : addressBits (top d (j+1)) ≤ (W.env 0).width := address_word limit
  have sub : (top d (j+1) : ℤ) - 6 = (top d j : ℤ) := by rw [SpineRAM.top_succ]; omega
  have prev : addressBits (top d j) ≤ (W.env 0).width :=
    address_word (i := top d j) (by rw [SpineRAM.top_succ] at limit; omega)
  refine Exec.block seekOps ?_ ?_ rfl rfl ?_
  · simp [seekOps, safeBlock, safeOp, Named.Op.lower, opInstr, opEval, operands,
      memoryAddresses, Finsupp.update_apply, rd.ptr, rd.six, rd.one, w6, w1, wp, sub, prev]
    omega
  · simp [seekOps, writesIn, Named.Op.lower, opWrite]
  · simp [seekOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply,
      rd.ptr, rd.six, rd.one, sub]

theorem parent_path (h : Room W n b) (pos : 0 < n) (high : 257 ≤ d)
    (limit : top d (j+1) ≤ W.hi) (rd : Primed d n (j+1) u)
    (row : WordsAt u (top d j) (record f p)) (fit : Fits b p)
    (idx : f.result.index ≤ Pick.count n) :
    Exec W (top d j+1) (top d j+4) armWrites parent u (parentTicks n f.result.index)
      (Scaled p n f.result.index) := by
  have low : 257 ≤ top d j := high.trans (Nat.le_add_right ..)
  obtain ⟨x, seek, ptr⟩ := seek_path (lo := top d j+1) (hi := top d j+4) h limit rd
  obtain ⟨_, num, den, index, _⟩ := SpineRAM.row_fields row
  have read (i : ℕ) (hi : top d j ≤ i) : x i = u i :=
    seek.frame i (by simp; omega)
  have words : WordsAt x (top d j+1) [p.num,p.den,f.result.index] := by
    simp only [wordsAt_cons, wordsAt_nil, and_true]
    exact ⟨(read _ (by omega)).trans num, (read _ (by omega)).trans den,
      (read _ (by omega)).trans index⟩
  obtain ⟨v, load, data⟩ := fetch_parent words (h.pair fit).1 (h.pair fit).2 (h.index idx)
    (by omega) (le_refl _) (show top d j+1+3 ≤ top d j+4 from le_rfl)
    (by rw [SpineRAM.top_succ] at limit; omega) ptr
    ((seek.frame _ (by decide)).trans rd.one) ((seek.frame _ (by decide)).trans rd.zero)
  simp only [List.cons.injEq, and_true] at data
  have rank := (load.frame 205 (by decide)).trans ((seek.frame 205 (by decide)).trans rd.rank)
  have one := (load.frame 23 (by decide)).trans ((seek.frame 23 (by decide)).trans rd.one)
  obtain ⟨z, calcPath, result⟩ := scale_path (lo := top d j+1) (hi := top d j+4)
    h pos fit idx rank one data.1 data.2.1 data.2.2
  have sub : ({26} : Finset ℕ) ⊆ armWrites := by decide
  have sub' : fetchWrites parentRegs ⊆ armWrites := by decide
  exact ⟨_, (seek.mono sub).seq ((load.mono sub').seq
    (calcPath.mono (Finset.subset_insert ..))), result⟩

def Original (v : Memory) : Prop := v 177 = 0 ∧ v 178 = 0 ∧ v 179 = 0

theorem original_path (h : Room W n b) (u : Memory) :
    Exec W lo hi armWrites original u 3 Original := by
  have reg := h.reg
  refine Exec.block [.const r[177] 0, .const r[178] 0, .const r[179] 0] ?_ ?_ rfl rfl ?_
  · simp [safeBlock, safeOp, Named.Op.lower, opInstr, operands, memoryAddresses]
    omega
  · simp [writesIn, Named.Op.lower, opWrite, armWrites, scaleWrites]
  · simp [Original, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply]

/-- At count zero the original arm uses only constants and a compiler transfer.
Choosing equal endpoints certifies the absence of even one indirect load. -/
theorem opt_zero (h : Room W n b) (rd : Primed d n 0 u) :
    Exec W lo hi armWrites opt u 6 Original := by
  obtain ⟨v, path, out⟩ := original_path (lo := lo) (hi := hi) h u
  have off : u 218 = 0 := rd.count
  refine ⟨_, path.no (r := r[218]) (by change ¬0 < u 218; omega) h.reg
    (by change bits (u 218) ≤ _; rw [off]; exact Nat.zero_le _) (by decide), ?_⟩
  simp [Original, Finsupp.update_apply, show ctl = 256 from rfl, out.1, out.2.1, out.2.2]

theorem opt_succ (h : Room W n b) (pos : 0 < n) (high : 257 ≤ d)
    (limit : top d (j+1) ≤ W.hi) (rd : Primed d n (j+1) u)
    (row : WordsAt u (top d j) (record f p)) (fit : Fits b p)
    (idx : f.result.index ≤ Pick.count n) :
    Exec W (top d j+1) (top d j+4) armWrites opt u (1+parentTicks n f.result.index)
      (Scaled p n f.result.index) := by
  obtain ⟨v, path, out⟩ := parent_path h pos high limit rd row fit idx
  have on : 0 < u 218 := by rw [rd.count]; omega
  have wd : bits (u 218) ≤ (W.env 0).width := by
    rw [rd.count]; exact address_word (i := j+1) (by unfold top at limit; omega)
  exact ⟨v, path.yes (r := r[218]) on h.reg wd, out⟩

#print axioms parent_path
#print axioms opt_zero
#print axioms opt_succ

end CVPRelease.SpineRise
