import ExactCVP.ReleaseScoreRAMMinCode

/-! # The initial load, each comparison, and both outcomes of selection -/

namespace CVPRelease.ScoreRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog loopLog_length)

variable {u out k w : ℕ} {f : Fin u → ℤ} {W : Window} {s : Memory}

theorem min_init_exact (hu : 0 < u) (high : 258 ≤ out) (finish : out+u ≤ W.hi)
    (h : Resident out f s) (fit : Fits w f) (width : w+1 ≤ (W.env 0).width) :
    ∃ a, ExactRun W (block minInit) s a 4 minWrites ∧ Tracking out f (u-1) a := by
  let i : Fin u := ⟨0,hu⟩
  have wu : addressBits u ≤ (W.env 0).width := address_word (i := u) (by omega)
  have wo : addressBits out ≤ (W.env 0).width := address_word (i := out) (by omega)
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have zero : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  have val : s out = f i := h.data i
  have bit := fit i
  have n32 : out ≠ 32 := by omega
  have n33 : out ≠ 33 := by omega
  have safe : safeBlock W minInit s := by
    simp [minInit, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, h.count, h.base, n32, n33, val, wu, wo, one, zero]
    omega
  have writes : writesIn minWrites minInit s := by
    simp [minInit, writesIn, Named.Op.lower, Op.writeAddress, mem_minWrites]
  have path := ExactRun.ofBlock minInit safe writes
  have best : Best f (u-(u-1)) i := by
    rw [show u-(u-1) = 1 by omega]
    exact Best.start hu f
  refine ⟨_, path, h.keep high path.frame, ?_, ?_, i, best, ?_, ?_⟩ <;>
    simp [minInit, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, h.count, h.base,
      n32, n33, val, i, Int.ofNat_sub hu]

structure Compared (out : ℕ) (f : Fin u → ℤ) (k : ℕ) (i j : Fin u) (s : Memory) : Prop where
  resident : Resident out f s
  one : s 32 = 1
  count : s 34 = (k : ℤ)
  index : s 33 = (i.val : ℤ)
  value : s 220 = f i
  next : s 35 = (j.val : ℤ)
  candidate : s 36 = f j
  diff : s 37 = f i - f j

theorem compare_exact {i j : Fin u} (idx : j.val = u-(k+1)) (hk : k < u-1)
    (high : 258 ≤ out) (finish : out+u ≤ W.hi) (h : Tracking out f (k+1) s)
    (index : s 33 = (i.val : ℤ)) (value : s 220 = f i)
    (fit : Fits w f) (width : w+1 ≤ (W.env 0).width) :
    ∃ a, ExactRun W (block compareOps) s a 5 minWrites ∧ Compared out f k i j a := by
  have wu : addressBits u ≤ (W.env 0).width := address_word (i := u) (by omega)
  have wo : addressBits out ≤ (W.env 0).width := address_word (i := out) (by omega)
  have wj : addressBits j.val ≤ (W.env 0).width := address_word (i := j.val) (by omega)
  have wk : bits ((k : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have wa : bits ((out : ℤ)+j.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have idEq : (u : ℤ) - (k+1 : ℤ) = (j.val : ℤ) := by omega
  have eff : ((out : ℤ)+j.val).toNat = out+j.val := by omega
  have n35 : out+j.val ≠ 35 := by omega
  have n36 : out+j.val ≠ 36 := by omega
  have := fit i
  have := fit j
  have safe : safeBlock W compareOps s := by
    simp [compareOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, h.resident.count, h.resident.base, h.one, h.count,
      value, idEq, eff, n35, n36, h.resident.data j, wu, wo, wa, wk, wj, one]
    omega
  have writes : writesIn minWrites compareOps s := by
    simp [compareOps, writesIn, Named.Op.lower, Op.writeAddress, mem_minWrites]
  have path := ExactRun.ofBlock compareOps safe writes
  refine ⟨_, path, h.resident.keep high path.frame, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [compareOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, h.resident.count,
      h.resident.base, h.one, h.count, index, value, idEq, eff, n35, n36, h.resident.data j]

theorem improve_exact {i j : Fin u} (high : 258 ≤ out) (finish : out+u ≤ W.hi)
    (h : Compared out f k i j s) (best : Best f j.val i) (next : u-k = j.val+1)
    (fit : Fits w f) (width : w+1 ≤ (W.env 0).width) :
    ∃ a, ExactRun W improve s a 3 minWrites ∧ Tracking out f k a := by
  have room : ctl < W.hi := by change 256 < W.hi; omega
  have cmp : bits (s 37) ≤ (W.env 0).width := by
    rw [h.diff]
    exact (bits_sub_bound _ _ (fit i) (fit j)).trans width
  by_cases better : f j < f i
  · have on : 0 < s 37 := by rw [h.diff]; omega
    have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
    have wj : addressBits j.val ≤ (W.env 0).width := address_word (i := j.val) (by omega)
    have := fit j
    have safe : safeBlock W replaceOps s := by
      simp [replaceOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
        memoryAddresses, Finsupp.update_apply, h.one, h.next, h.candidate, wj, one]
      omega
    have writes : writesIn minWrites replaceOps s := by
      simp [replaceOps, writesIn, Named.Op.lower, Op.writeAddress, mem_minWrites]
    have path := improve_yes room on cmp (ExactRun.ofBlock replaceOps safe writes)
    refine ⟨_, path, h.resident.keep high path.frame, ?_, ?_, j, next.symm ▸ best.replace better,
      ?_, ?_⟩ <;> simp [replaceOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
        h.one, h.next, h.candidate, h.count]
  · have off : ¬ 0 < s 37 := by rw [h.diff]; omega
    refine ⟨_, improve_no room off cmp, Tracking.control ?_ high⟩
    exact ⟨h.resident, h.one, h.count, i, next.symm ▸ best.retain (le_of_not_gt better),
      h.index, h.value⟩

theorem min_step (high : 258 ≤ out) (finish : out+u ≤ W.hi)
    (fit : Fits w f) (width : w+1 ≤ (W.env 0).width) (hk : k < u-1)
    (h : Tracking out f (k+1) s) :
    ∃ a, ExactRun W minBody s a 8 minWrites ∧ Tracking out f k a := by
  let j : Fin u := ⟨u-(k+1), by omega⟩
  obtain ⟨i, best, index, value⟩ := h.winner
  obtain ⟨a, read, cmp⟩ := compare_exact (j := j) rfl hk high finish h index value fit width
  obtain ⟨b, check, done⟩ := improve_exact high finish cmp best (by dsimp [j]; omega) fit width
  exact ⟨b, read.seq check, done⟩

theorem min_exact (hu : 0 < u) (high : 258 ≤ out) (finish : out+u ≤ W.hi)
    (h : Resident out f s) (fit : Fits w f) (width : w+1 ≤ (W.env 0).width) :
    ∃ a, ExactRun W minText s a (minTicks u) minWrites ∧ Tracking out f 0 a ∧ a ctl = 1 := by
  obtain ⟨a, init, first⟩ := min_init_exact hu high finish h fit width
  have room : ctl < W.hi := by change 256 < W.hi; omega
  have bound : u-1 ≤ W.hi := by omega
  obtain ⟨b, loop, done⟩ := ExactRun.countdown (r := 34) (b := minBody)
    (I := Tracking out f) (E := minWrites) (ticks := 8) room (by decide) bound
    (fun _ _ inv => inv.count) (fun _ _ inv => inv.control high)
    (fun _ _ hk inv => min_step high finish fit width hk inv) first
  exact ⟨b, init.seq loop, done⟩

#print axioms min_exact

end CVPRelease.ScoreRAM
