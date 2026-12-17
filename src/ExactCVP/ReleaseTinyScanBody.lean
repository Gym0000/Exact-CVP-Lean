import ExactCVP.ReleaseTinyScanCalls

/-! # Initialization, dynamic continuation and the single physical body -/

namespace CVPRelease.TinyScan

open LinftySVP.Algorithm (Memory bits Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table Vec digits solve)
open Tiny (leafCount)
open ScoreRAM (Traced)
open Edge (RowAt TableAt ExactRun Observed Log)

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {W : Window} {p : Ports} {n w a j : ℕ} {C : Table n} {b : Vec n}
  {s u y : Memory}

theorem init_exact (l : Layout W p n) (h : Input p C b s) :
    ∃ u, Traced W (block initOps) s u 6 low (List.replicate 6 none) ∧ Inv p C b 0 u := by
  have room := l.room
  have wn := address_word l.rank
  have wf := address_word l.freeEnd
  have wb : bits ((p.free : ℤ) + n) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word l.baseEnd
  have safe : safeBlock W initOps s := by
    simp [initOps, safeBlock, safeOp, -LinftySVP.Search.bits_natCast, Named.Op.lower,
      instruction, eval, operands, memoryAddresses, Finsupp.update_apply,
      h.args.rank, h.args.scratch, wn, wf, wb, l.one]
    omega
  have wr : writesIn {30,31,215,217,214,219} initOps s := by
    simp [initOps, writesIn, Named.Op.lower, writeAddress]
  let m := evalBlock initOps s
  have path : Traced W (block initOps) s m 6 {30,31,215,217,214,219} (List.replicate 6 none) :=
    ⟨ExactRun.ofBlock initOps safe wr, rfl, Observed.ops _ (by simp [initOps, Named.Op.lower]) rfl⟩
  have all := path.enlarge (show ({30,31,215,217,214,219} : Finset ℕ) ⊆ low by decide)
  have keep := h.keep l.toSeparate (all.frame.mono low_sub) (path.frame 216 (by decide))
  refine ⟨m, all, ⟨keep, fun _ g => (Nat.not_lt_zero _ g).elim, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, fun g => (Nat.lt_irrefl _ g).elim⟩ <;>
    simp [m, initOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      h.args.rank, h.args.scratch, cursor, base]

theorem advance_exact (l : Layout W p n) (h : Emitted p C b a s) (ha : a < leafCount n) :
    ∃ u, Traced W (block advanceOps) s u 3 low [none,none,none] ∧ Inv p C b (a+1) u := by
  have r := h.ready
  have room := l.room
  have wn := address_word l.rank
  have wc := address_word l.count
  have wa := address_word (ha.le.trans l.count)
  have ws : bits ((a : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (ha.trans_le l.count)
  have wp := address_word ((cursor_mono p n ha.le).trans l.roomEnd)
  have safe : safeBlock W advanceOps s := by
    simp [advanceOps, safeBlock, safeOp, -LinftySVP.Search.bits_natCast, Named.Op.lower,
      instruction, eval, operands, memoryAddresses, Finsupp.update_apply,
      r.input.args.rank, r.ordinal, h.count, r.dest, r.flag, wn, wc, wa, ws, wp, l.one]
    omega
  have wr : writesIn {31,30,214} advanceOps s := by
    simp [advanceOps, writesIn, Named.Op.lower, writeAddress]
  let m := evalBlock advanceOps s
  have path : Traced W (block advanceOps) s m 3 {31,30,214} [none,none,none] :=
    ⟨ExactRun.ofBlock advanceOps safe wr, rfl,
      Observed.ops _ (by simp [advanceOps, Named.Op.lower]) rfl⟩
  have all := path.enlarge (show ({31,30,214} : Finset ℕ) ⊆ low by decide)
  have keep := r.input.keep l.toSeparate (all.frame.mono low_sub) (path.frame 216 (by decide))
  refine ⟨m, all, ⟨keep, (r.rows.extend h.row).keep l.toSeparate all.frame, ?_, ?_,
    (path.frame 215 (by decide)).trans r.stride, (path.frame 217 (by decide)).trans r.flag,
    (path.frame 219 (by decide)).trans r.first⟩, ?_,
    fun _ => ⟨(path.frame 220 (by decide)).trans h.count, (path.frame 211 (by decide)).trans h.cut,
      (path.frame 212 (by decide)).trans h.matrix⟩⟩
  · simp [m, advanceOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      r.ordinal, r.flag]
  · simp [m, advanceOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      r.dest, r.input.args.rank, cursor_step]
  · simp [m, advanceOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      r.ordinal, h.count, r.flag, Int.natCast_sub ha]

def bodyLog (p : Ports) (C : Table n) (b : Vec n) (a : ℕ) : Log :=
  (([none,none] ++ DigitRAM.accessLog p.free n a) ++
    ([none,none] ++ BackRAM.backLog (ports p n a) C b (digits n a) le_rfl)) ++ [none,none,none]

theorem body_length (p : Ports) (C : Table n) (b : Vec n) (a : ℕ) :
    (bodyLog p C b a).length = bodyTicks n := by
  simp only [bodyLog, List.length_append, DigitRAM.log_length, BackRAM.backLog_length]
  rfl

theorem body_exact (l : Layout W p n) (f : Fits w C b) (wide : width n w ≤ (W.env 0).width)
    (ha : a < leafCount n) (h : Inv p C b a s) :
    ∃ u, Traced W body s u (bodyTicks n) (writes p n) (bodyLog p C b a) ∧
      Inv p C b (a+1) u := by
  obtain ⟨m, digit, r, d⟩ := digit_exact l h.ready ha wide
  obtain ⟨v, back, hrow⟩ := back_exact l r ha f wide d
  obtain ⟨u, advance, next⟩ := advance_exact l hrow ha
  exact ⟨u, ((digit.seq back).enlarge (kernel_sub ha)).seq (advance.enlarge low_sub), next⟩

#print axioms init_exact
#print axioms advance_exact
#print axioms body_exact

end CVPRelease.TinyScan
