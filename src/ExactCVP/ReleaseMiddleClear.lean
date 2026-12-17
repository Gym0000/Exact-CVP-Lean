import ExactCVP.ReleaseMiddleControl

/-!
# Physical initialization

The three instructions of each clear iteration are Pilot.B.sortZeroOps.
Reprove the block at its exact cost with a narrower register frame. The
prelude doubles the supplied row count inside the machine.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Middle

open Chronology
open Slots (Exact)

variable {w : Window} {u n k j : ℕ} {p : Bases} {m v : Memory}
    {a : Layout u} {side : Fin u → Bool} {s : Bank u} {hs : List (Hit u)}
    {i x y : Fin u} {b : Bool}

open Pilot.B (SortRegs SortZeros sortZeroOps sortWord)

theorem startClear_exact (sp : Space w p u) (rows : m 202 = (u : ℤ)) :
    Exact w (block startClear) m 3 regs (fun z => SortRegs z (2*u) 0) := by
  have room := sp.room
  have wu : addressBits u ≤ (w.env 0).width := address_word sp.count
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  apply Exact.block
  · simp [startClear, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, rows, wu, w1, show bits (0 : ℤ) = 0 from rfl]
    omega
  · simp [startClear, writesIn, Named.Op.lower, Op.writeAddress, mem_regs]
  · simp [startClear, SortRegs, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      rows, two_mul]

theorem zero_step_exact (sp : Space w p u) (hj : j < 2*u)
    (ptr : m 221 = (p.tmp : ℤ)) (h : SortRegs m (j+1) 0) :
    Exact w (block sortZeroOps) m 3 (insert (p.tmp+j) regs)
      (fun z => SortRegs z j 0 ∧ z (p.tmp+j) = 0) := by
  obtain ⟨cnt, unit, zero⟩ := h
  have high := sp.tmpHigh
  have top := sp.tmpEnd
  have addr : ((p.tmp : ℤ) + j).toNat = p.tmp+j := by omega
  have ne (q : ℕ) (hq : q ≤ 256) : q ≠ p.tmp+j := by omega
  apply Exact.block
  · simp [sortZeroOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, cnt, unit, zero, ptr, addr]
    repeat' apply And.intro
    all_goals first | exact sortWord (by omega) (by omega) | exact address_word (by omega) | omega
  · simp [sortZeroOps, writesIn, Named.Op.lower, Op.writeAddress, Op.eval,
      Finsupp.update_apply, cnt, unit, ptr, addr, mem_regs]
  · simp [SortRegs, sortZeroOps, evalBlock, Named.Op.lower, Op.eval,
      Finsupp.update_apply, cnt, unit, zero, ptr, addr, ne]

/-- A run with countdown j clears exactly the first j words. The suffix
is outside even the transient write prefix of this run. -/
theorem zero_loop_exact (sp : Space w p u) (hj : j ≤ 2*u)
    (ptr : m 221 = (p.tmp : ℤ)) (h : SortRegs m j 0) :
    Exact w (.whilePos r[22] (block sortZeroOps)) m (6*j+3) (regs ∪ rg p.tmp j)
      (fun z => SortZeros z p.tmp j) := by
  have high := sp.tmpHigh
  have top := sp.tmpEnd
  induction j generalizing m with
  | zero =>
    refine stop_exact sp.room (Finset.mem_union_left _ ctrl_mem) h.1 ?_
    intro c hc
    omega
  | succ j ih =>
    have on : 0 < m (r[22] : Fin 256).val := by change 0 < m 22; rw [h.1]; omega
    have wide : bits (m (r[22] : Fin 256).val) ≤ (w.env 0).width := by
      change bits (m 22) ≤ _
      rw [h.1]
      exact address_word (by omega)
    obtain ⟨v,body,⟨cnt,here⟩,fr,pre⟩ := zero_step_exact sp hj ptr h
    have ctrl : ctl ∈ insert (p.tmp+j) regs := Finset.mem_insert_of_mem ctrl_mem
    have f := fr.update ctrl 1
    have ptr' := (f 221 (by simp only [Finset.mem_insert, mem_regs]; omega)).trans ptr
    have cnt' : SortRegs (v.update ctl 1) j 0 := by
      simpa [SortRegs, show ctl = 256 from rfl] using cnt
    obtain ⟨z,tail,cleared,fz,pz⟩ := ih (by omega) ptr' cnt'
    have keep : z (p.tmp+j) = 0 := by
      rw [fz _ (by simp only [Finset.mem_union, mem_regs, mem_rg]; omega)]
      simpa [show ctl = 256 from rfl, show p.tmp+j ≠ 256 by omega] using here
    have sub : insert (p.tmp+j) regs ⊆ regs ∪ rg p.tmp (j+1) :=
      Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ (mem_rg.mpr ⟨by omega, by omega⟩),
        Finset.subset_union_left⟩
    have sub' : regs ∪ rg p.tmp j ⊆ regs ∪ rg p.tmp (j+1) :=
      Finset.union_subset_union (Finset.Subset.refl _) (rg_mono (by omega))
    rw [show 6*(j+1)+3 = 1+3+2+(6*j+3) by omega]
    refine ⟨z,Steps.whileMore on sp.room wide body tail, ?_, (f.mono sub).trans (fz.mono sub'),
      prefixIn_whileMore on (sub ctrl) body (prefixIn_mono pre sub) (prefixIn_mono pz sub')⟩
    intro c hc
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hc) with lt | rfl
    · exact cleared c lt
    · exact keep

theorem clear_exact (sp : Space w p u) (data : Input p a side m) :
    Exact w clearLanes m (12*u+6) (regs ∪ rg p.tmp (2*u))
      (fun z => Input p a side z ∧ Cells (u := u) p (fun _ => .blank) z) := by
  rw [show 12*u+6 = 3+(6*(2*u)+3) by omega]
  refine (startClear_exact sp data.rows).seq Finset.subset_union_left ?_
  intro v fr cnt
  have now := data.frame sp (fr.mono regs_sub)
  refine (zero_loop_exact sp le_rfl now.tmp cnt).mono (Finset.Subset.refl _) ?_
  intro z fz zeros
  exact ⟨now.frame sp (fz.mono Finset.subset_union_left), Cells.zeros zeros⟩

theorem clear_run (sp : Space w p u) (data : Input p a side m) :
    Runs w clearLanes m (12*u+6) (regs ∪ rg p.tmp (2*u))
      (fun z => Input p a side z ∧ Cells (u := u) p (fun _ => .blank) z) :=
  (clear_exact sp data).runs

end CVPRelease.Middle
