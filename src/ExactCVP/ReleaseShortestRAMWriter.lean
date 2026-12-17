import ExactCVP.ReleaseShortestRAMUnits

/-! Physical writes and their exact order at every placement. -/

namespace CVPRelease.ShortestRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog)
open ScoreRAM

open Chunks (blockLog indirect)

variable {W : Window} {s : LinftySVP.Algorithm.Memory} {a n k t : ℕ}

theorem cell_safe (high : 258 ≤ a) (cap : a+n*n ≤ W.hi) (ht : t < n*n)
    (idx : s 122 = (t : ℤ)) (inv : PrefixRows a n (k+1) s) (hk : k < n*n) :
    safeBlock W unitOps s := by
  have := Nat.le_mul_self n
  have bound := Nat.mod_lt t (Nat.succ_pos n)
  have wm : LinftySVP.Algorithm.bits ((t : ℤ) % ((n : ℤ)+1)) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ, ← Int.natCast_emod]
    exact address_word (by omega)
  have wd : LinftySVP.Algorithm.bits ((t : ℤ) % ((n : ℤ)+1) + 1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ n, ← Int.natCast_emod, ← Int.natCast_succ]
    exact address_word (by omega)
  have wn : LinftySVP.Algorithm.bits ((n : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have wk : LinftySVP.Algorithm.bits ((k : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have wa : LinftySVP.Algorithm.addressBits a ≤ (W.env 0).width := address_word (i := a) (by omega)
  have wt : LinftySVP.Algorithm.addressBits t ≤ (W.env 0).width := address_word (i := t) (by omega)
  have wp : LinftySVP.Algorithm.bits ((a : ℤ)+t) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  have one : LinftySVP.Algorithm.bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wi : LinftySVP.Algorithm.bits (indicator n t) ≤ (W.env 0).width := (indicator_bit _ _).trans one
  unfold indicator at wi
  simp [unitOps, safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction, LinftySVP.Algorithm.Structured.Op.eval, operands,
    memoryAddresses, Finsupp.update_apply, inv.base, inv.one, inv.count, idx, inv.stride,
    wm, wd, wn, wk, wa, wt, wp, one, wi]
  omega

theorem unit_step (high : 258 ≤ a) (cap : a+n*n ≤ W.hi) (j : Fin (n*n))
    (inv : PrefixRows a n (j.val+1) s) :
    ∃ y, Traced W (block unitOps) s y 7 (unitArea a n) (unitCellLog a n j.rev.val) ∧
      PrefixRows a n j.val y := by
  have rev : j.rev.val = n*n-(j.val+1) := by simp [Fin.rev]
  have idx : s 122 = (j.rev.val : ℤ) := by rw [rev, inv.index]
  have safe := cell_safe high cap j.rev.isLt idx inv j.isLt
  have wr : writesIn (unitArea a n) unitOps s := by
    simp [unitOps, writesIn, unitArea, mem_rg, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress, LinftySVP.Algorithm.Structured.Op.eval,
      Finsupp.update_apply, inv.base, idx]
    omega
  have next : ((n*n-j.val : ℕ) : ℤ) = (j.rev.val : ℤ)+1 := by omega
  refine ⟨_, ⟨ExactRun.ofBlock unitOps safe wr, rfl, ?_⟩, ?_⟩
  · apply Observed.ops _ (by simp [unitOps, Named.Op.lower])
    simp [unitOps, blockLog, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction, LinftySVP.Algorithm.Structured.Op.eval, indirect,
      Finsupp.update_apply, inv.base, idx, inv.one, inv.stride, unitCellLog, indicator]
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp (disch := omega) [unitOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply,
      inv.base, idx, ite_eq_right]
  · simp (disch := omega) [unitOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply,
      inv.base, idx, inv.one, ite_eq_right]
  · simp (disch := omega) [unitOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply,
      inv.base, idx, inv.count, inv.one, ite_eq_right]
  · simp (disch := omega) [unitOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply,
      inv.base, idx, inv.one, next, ite_eq_right]
  · simp (disch := omega) [unitOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply,
      inv.base, idx, inv.stride, ite_eq_right]
  · intro i hi
    by_cases eq : i = j.rev.val
    · subst i
      simp [unitOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply,
        inv.base, inv.one, idx, inv.stride, indicator]
      omega
    · simp (disch := omega) [unitOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply,
        inv.base, idx, ite_eq_right, inv.total i (by omega)]

theorem units_exact (high : 258 ≤ a) (cap : a+n*n ≤ W.hi) (total : n+k ≤ W.hi)
    (base : s 214 = (a : ℤ)) (rank : s 211 = (n : ℤ)) (count : s 126 = (k : ℤ)) :
    ∃ y, Traced W unitsText s y (unitsTicks n) (unitsWrites a n) (unitsLog a n) ∧
      TableAt y a (SVPBoost.unit (n := n)) ∧ y 215 = ((n+k : ℕ) : ℤ) := by
  obtain ⟨x, setup, start, rowsCount⟩ := setup_exact high cap total base rank count
  have room : ctl < W.hi := by change 256 < W.hi; omega
  have ctrl : ctl ∈ unitArea a n := by simp [unitArea, show ctl = 256 from rfl]
  obtain ⟨y, loop, done, _⟩ := Traced.countdown (reg := 121) (b := block unitOps)
    (I := PrefixRows a n) (f := fun j : Fin (n*n) => unitCellLog a n j.rev.val) (k := 7)
    room ctrl (by omega) (fun _ => rfl) (fun _ _ h => h.count) (fun _ _ h => h.control high)
    (fun j _ h => unit_step high cap j h) start
  refine ⟨y, setup.seq (loop.enlarge (unit_sub a n)), ?_, ?_⟩
  · intro i j
    rw [Nat.add_assoc, done.total _ (by simpa using Edge.flat_bound i j), indicator_cell]
  · exact (loop.frame 215 (by simp [unitArea, mem_rg]; omega)).trans rowsCount

#print axioms unit_step
#print axioms units_exact

end CVPRelease.ShortestRAM
