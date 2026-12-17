import ExactCVP.ReleaseBackRAMLayout

/-! # Both physical paths through the offset flag -/

namespace CVPRelease.BackRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table Vec)
open Edge (ExactRun Observed Log edgeWrites)
open ScoreRAM (Traced)
open Chunks (blockLog indirect)
open LinftySVP.Algorithm renaming Memory → Mem, bits → wordBits
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → opEval,
  writeAddress → writeAddr

variable {W : Window} {s y : Mem} {p : Ports} {n k w : ℕ}
  {A : Table n} {b o v : Vec n}

def shiftLog (p : Ports) (i : Fin n) (a : ℤ) : Log :=
  [none, none, none, if p.shifted then some (.read (p.off+i.val) a) else none]

theorem observe_yes {log : Log} (on : 0 < s 217)
    (obs : Observed (block shiftOps) s log) :
    Observed chooseText s ([none] ++ log) := by
  intro P v hm live code
  have placed : At P v.pc (fragment ctl (.ifPos 217 (lowered (block shiftOps)) .skip) v.pc) :=
    code
  obtain ⟨head, _, _, take⟩ := Returning.if_parts placed
  let x := testState 217 (v.pc+0+3) v
  have pc : x.pc = v.pc+0+3 := by simp [x, LinftySVP.Algorithm.Structured.testState_pc, hm, on]
  exact (Chunks.Follows.jump head).append (test_run live head) (obs P x hm rfl (pc ▸ take))

theorem observe_no (off : ¬ 0 < s 217) :
    Observed chooseText s [none,none,none] := by
  intro P v hm live code
  have placed : At P v.pc (fragment ctl (.ifPos 217 (lowered (block shiftOps)) .skip) v.pc) :=
    code
  obtain ⟨head, _, skip, _⟩ := Returning.if_parts placed
  let x := testState 217 (v.pc+0+3) v
  have pc : x.pc = v.pc+1 := by simp [x, LinftySVP.Algorithm.Structured.testState_pc, hm, off]
  have atExit : At P x.pc [.const ctl 1, .jmpPos ctl (v.pc+0+3+(lowered (block shiftOps)).size)] :=
    pc.symm ▸ skip
  exact (Chunks.Follows.jump head).append (test_run live head)
    (Chunks.Follows.transfer (s := x) rfl atExit)

def shiftWrites : Finset ℕ := {21,256}

theorem shift_sub : shiftWrites ⊆ edgeWrites := by decide

theorem choose_exact (i : Fin n) (l : Layout W p n) (h : Input p k A b o s)
    (count : s 26 = (i.val : ℤ)) (zero : s 21 = 0) (fit : wordBits (o i) ≤ (W.env 0).width) :
    ∃ y, Traced W chooseText s y 3 shiftWrites
      [none,none,if p.shifted then some (.read (p.off+i.val) (o i)) else none] ∧
      y 21 = o i := by
  have room := l.room
  have sel := h.args.flag
  have val := h.shift i
  by_cases en : p.shifted = true
  · rw [ite_eq_left en] at sel val ⊢
    have on : 0 < s 217 := by omega
    have flag : wordBits (s 217) ≤ (W.env 0).width := by
      rw [sel]
      exact address_word (i := 1) (by omega)
    obtain ⟨lo, hi, _⟩ := l.offsetOK en
    have wo : LinftySVP.Algorithm.addressBits p.off ≤ (W.env 0).width :=
      address_word (i := p.off) (by omega)
    have wi : LinftySVP.Algorithm.addressBits i.val ≤ (W.env 0).width :=
      address_word (i := i.val) (by omega)
    have wa : wordBits ((p.off : ℤ)+i.val) ≤ (W.env 0).width := by
      rw [← Nat.cast_add]
      exact address_word (by omega)
    have eff : ((p.off : ℤ)+i.val).toNat = p.off+i.val := by omega
    have ne : p.off+i.val ≠ 21 := by omega
    have safe : safeBlock W shiftOps s := by
      simp [shiftOps, safeBlock, safeOp, Named.Op.lower, instr, opEval, operands,
        memoryAddresses, Finsupp.update_apply, h.args.off en, count, wo, wi, wa, eff, ne, val, fit]
      omega
    have wr : writesIn shiftWrites shiftOps s := by
      simp [shiftOps, writesIn, Named.Op.lower, writeAddr, shiftWrites]
    have read := ExactRun.ofBlock shiftOps safe wr
    have take : Build.Trace W shiftWrites (block shiftOps) s (evalBlock shiftOps s) 2 :=
      ⟨read.steps, read.frame, read.writes⟩
    have yes := Build.Trace.ifPos (r := ⟨217, by decide⟩) (b := .skip) on room flag take
    have obs : Observed (block shiftOps) s [none,some (.read (p.off+i.val) (o i))] := by
      apply Observed.ops _ (by simp [shiftOps, Named.Op.lower])
      simp [shiftOps, blockLog, Named.Op.lower, instr, opEval, indirect, Finsupp.update_apply,
        h.args.off en, count, eff, ne, val]
    refine ⟨_, ⟨⟨yes.steps, yes.frame, yes.writes⟩, rfl, observe_yes on obs⟩, ?_⟩
    simp [shiftOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply, h.args.off en,
      count, eff, ne, val]
  · rw [ite_eq_right en] at sel val ⊢
    have off : ¬ 0 < s 217 := by omega
    have flag : wordBits (s 217) ≤ (W.env 0).width := sel ▸ Nat.zero_le _
    have no := Build.Trace.ifNonpos (r := ⟨217, by decide⟩) (a := block shiftOps) off room flag
      (by decide : ctl ∈ shiftWrites) (Build.Trace.skip W shiftWrites s)
    refine ⟨_, ⟨⟨no.steps, no.frame, no.writes⟩, rfl, observe_no off⟩, ?_⟩
    simp [show ctl = 256 from rfl, Finsupp.update_apply, zero, val.symm]

/-- Register 21 receives either a loaded signed word or the physical zero.
The latter path has no indirect access and needs no offset pointer. -/
theorem shift_exact (i : Fin n) (l : Layout W p n) (h : Input p k A b o s)
    (count : s 26 = (i.val : ℤ)) (fit : wordBits (o i) ≤ (W.env 0).width) :
    ∃ y, Traced W shiftText s y 4 shiftWrites (shiftLog p i (o i)) ∧ y 21 = o i := by
  have room := l.room
  have z : wordBits 0 ≤ (W.env 0).width := Nat.zero_le _
  have safe : safeBlock W defaultOps s := by
    simp [defaultOps, safeBlock, safeOp, Named.Op.lower, instr, operands, memoryAddresses, z]
    omega
  have wr : writesIn shiftWrites defaultOps s := by
    simp [defaultOps, writesIn, Named.Op.lower, writeAddr, shiftWrites]
  have start : Traced W (block defaultOps) s (evalBlock defaultOps s) 1 shiftWrites [none] :=
    ⟨ExactRun.ofBlock defaultOps safe wr, rfl,
      Observed.ops _ (by simp [defaultOps, Named.Op.lower]) rfl⟩
  have next := h.keep l (start.frame.mono (shift_sub.trans (edge_sub.trans scratch_sub)))
  have zero : evalBlock defaultOps s 21 = 0 := by
    simp [defaultOps, evalBlock, Named.Op.lower, opEval]
  obtain ⟨y, path, value⟩ := choose_exact i l next
    ((start.frame 26 (by decide)).trans count) zero fit
  exact ⟨y, start.seq path, value⟩

#print axioms shift_exact

end CVPRelease.BackRAM
