import ExactCVP.ReleaseRootPassLoop

/-! Count initialization. The frame excludes both ID arrays even transiently. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.RootPass

open Chronology
open Slots (Exact)
open Middle (Bases byHome slot)

variable {w : Window} {u B b k j n : ℕ} {p : Bases} {m v : Memory}
    {a : Layout u} {side : Fin u → Bool} {f : Fin u → ℕ}
    {i l x y : Fin u} {d e : Bool} {hs : List (Hit u)}

open Pilot.B (SortRegs SortZeros sortZeroOps sortWord)
open Middle (startClear clearLanes)

def clearing (p : Bases) (n : ℕ) : Finset ℕ := Middle.regs ∪ rg p.tmp n

theorem clear_sub : clearing p (2*u) ⊆ scratch p u := by
  apply Finset.union_subset_union _ (rg_mono (by omega))
  intro q h
  rw [Middle.mem_regs] at h
  rw [mem_regs]
  omega

theorem begin_exact (sp : Space w p u B) (rows : m 202 = (u : ℤ)) :
    Exact w (block startClear) m 3 Middle.regs (fun z => SortRegs z (2*u) 0) := by
  have room := sp.room
  have wu : addressBits u ≤ (w.env 0).width := address_word sp.count
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  apply Exact.block
  · simp [startClear, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, rows, wu, w1, show bits (0 : ℤ) = 0 from rfl]
    omega
  · simp [startClear, writesIn, Named.Op.lower, Op.writeAddress, Middle.mem_regs]
  · simp [startClear, SortRegs, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      rows, two_mul]

theorem clear_one (sp : Space w p u B) (hj : j < 2*u)
    (ptr : m 221 = (p.tmp : ℤ)) (h : SortRegs m (j+1) 0) :
    Exact w (block sortZeroOps) m 3 (insert (p.tmp+j) Middle.regs)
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
      Finsupp.update_apply, cnt, unit, ptr, addr, Middle.mem_regs]
  · simp [SortRegs, sortZeroOps, evalBlock, Named.Op.lower, Op.eval,
      Finsupp.update_apply, cnt, unit, zero, ptr, addr, ne]

theorem clear_loop (sp : Space w p u B) (hj : j ≤ 2*u)
    (ptr : m 221 = (p.tmp : ℤ)) (h : SortRegs m j 0) :
    Exact w (.whilePos r[22] (block sortZeroOps)) m (6*j+3) (clearing p j)
      (fun z => SortZeros z p.tmp j) := by
  have high := sp.tmpHigh
  have top := sp.tmpEnd
  induction j generalizing m with
  | zero =>
    refine Middle.stop_exact sp.room (Finset.mem_union_left _ Middle.ctrl_mem) h.1 ?_
    intro c hc
    omega
  | succ j ih =>
    have on : 0 < m (r[22] : Fin 256).val := by change 0 < m 22; rw [h.1]; omega
    have wide : bits (m (r[22] : Fin 256).val) ≤ (w.env 0).width := by
      change bits (m 22) ≤ _
      rw [h.1]
      exact address_word (by omega)
    obtain ⟨v,body,⟨cnt,here⟩,fr,pre⟩ := clear_one sp hj ptr h
    have ctrl : ctl ∈ insert (p.tmp+j) Middle.regs := Finset.mem_insert_of_mem Middle.ctrl_mem
    have f := fr.update ctrl 1
    have ptr' := (f 221 (by simp only [Finset.mem_insert, Middle.mem_regs]; omega)).trans ptr
    have cnt' : SortRegs (v.update ctl 1) j 0 := by
      simpa [SortRegs, show ctl = 256 from rfl] using cnt
    obtain ⟨z,tail,cleared,fz,pz⟩ := ih (by omega) ptr' cnt'
    have keep : z (p.tmp+j) = 0 := by
      rw [fz _ (by simp only [clearing, Finset.mem_union, Middle.mem_regs, mem_rg]; omega)]
      simpa [show ctl = 256 from rfl, show p.tmp+j ≠ 256 by omega] using here
    have sub : insert (p.tmp+j) Middle.regs ⊆ clearing p (j+1) :=
      Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ (mem_rg.mpr ⟨by omega, by omega⟩),
        Finset.subset_union_left⟩
    have sub' : clearing p j ⊆ clearing p (j+1) :=
      Finset.union_subset_union (Finset.Subset.refl _) (rg_mono (by omega))
    rw [show 6*(j+1)+3 = 1+3+2+(6*j+3) by omega]
    refine ⟨z,Steps.whileMore on sp.room wide body tail, ?_, (f.mono sub).trans (fz.mono sub'),
      prefixIn_whileMore on (sub ctrl) body (prefixIn_mono pre sub) (prefixIn_mono pz sub')⟩
    intro c hc
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hc) with lt | rfl
    · exact cleared c lt
    · exact keep

theorem clear_exact (sp : Space w p u B) (data : Input p a side B m) :
    Exact w clearLanes m (12*u+6) (clearing p (2*u))
      (fun z => Input p a side B z ∧ Cells p a side 0 z) := by
  have high := sp.tmpHigh
  rw [show 12*u+6 = 3+(6*(2*u)+3) by omega]
  refine (begin_exact sp data.rows).seq Finset.subset_union_left ?_
  intro v fr cnt
  have ptr := (fr 221 (by rw [Middle.mem_regs]; omega)).trans data.tmp
  refine (clear_loop sp le_rfl ptr cnt).mono (Finset.Subset.refl _) ?_
  intro z fz zeros
  have frame := (fr.mono Finset.subset_union_left).trans fz
  have keep (q : ℕ) (lo : 200 ≤ q) (hi : q ≤ 205) : z q = m q :=
    frame _ (by simp only [Finset.mem_union, Middle.mem_regs, mem_rg]; omega)
  exact ⟨⟨data.toSources.keep sp (frame.mono (clear_sub.trans Finset.subset_union_left)),
    (keep _ (by decide) (by decide)).trans data.rows,
    (keep _ (by decide) (by decide)).trans data.quota⟩, Cells.zeros a side zeros⟩

end CVPRelease.RootPass
