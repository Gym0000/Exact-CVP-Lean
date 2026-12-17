import ExactCVP.ReleaseClipRAMLoop

/-! # Compute the radius by doubling, multiply by the scale, then square -/

namespace CVPRelease.ClipRAM

open LinftySVP.Algorithm (bits addressBits Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun)

open Chunks (blockLog indirect)
open Edge (Observed Log loopLog)
open ScoreRAM (Traced)

variable {W : Window} {s : Memory} {w u k : ℕ} {e : ℤ}

structure Doubling (u k : ℕ) (s : Memory) : Prop where
  one : s 20 = 1
  count : s 21 = (k : ℤ)
  acc : s 221 = 2^(u-k)

theorem Doubling.control (h : Doubling u k s) : Doubling u k (s.update ctl 1) := by
  constructor <;> simp [show ctl = 256 from rfl, Finsupp.update_apply, h.one, h.count, h.acc]

def powerLog (u : ℕ) : Log :=
  [none,none,none] ++ loopLog (fun _ : Fin u => [none,none]) u le_rfl

theorem power_init (room : 256 < W.hi) (arg : s 218 = (u : ℤ)) (wide : u+1 ≤ (W.env 0).width) :
    ∃ a, Traced W (block powerInit) s a 3 powerWrites [none,none,none] ∧ Doubling u u a := by
  have wu : addressBits u ≤ (W.env 0).width :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (Nat.le_of_succ_le wide)
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W powerInit s := by
    simp [powerInit, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, arg, wu, one]
    omega
  have wr : writesIn powerWrites powerInit s := by
    simp [powerInit, writesIn, Named.Op.lower, writeAddress, powerWrites]
  refine ⟨_, ⟨ExactRun.ofBlock _ safe wr, rfl, ?_⟩, ?_⟩
  · apply Observed.ops _ (by simp [powerInit, Named.Op.lower])
    simp [powerInit, blockLog, Named.Op.lower, instruction, indirect]
  constructor <;> simp [powerInit, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, arg]

theorem double_step (room : 256 < W.hi) (wide : u+1 ≤ (W.env 0).width)
    (hk : k < u) (h : Doubling u (k+1) s) :
    ∃ a, Traced W (block doubleOps) s a 2 powerWrites [none,none] ∧ Doubling u k a := by
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wk : bits ((k : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have wa : bits ((2 : ℤ)^(u-(k+1))) ≤ (W.env 0).width :=
    (radius_bits _).trans (by omega)
  have step : (2 : ℤ)^(u-(k+1)) + 2^(u-(k+1)) = 2^(u-k) := by
    rw [← Nat.sub_add_cancel (show 1 ≤ u-k by omega), Nat.sub_sub, pow_succ, mul_two]
  have safe : safeBlock W doubleOps s := by
    simp [doubleOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, h.count, h.one, h.acc, wa, wk, one]
    omega
  have wr : writesIn powerWrites doubleOps s := by
    simp [doubleOps, writesIn, Named.Op.lower, writeAddress, powerWrites]
  refine ⟨_, ⟨ExactRun.ofBlock _ safe wr, rfl, ?_⟩, ?_⟩
  · apply Observed.ops _ (by simp [doubleOps, Named.Op.lower])
    simp [doubleOps, blockLog, Named.Op.lower, instruction, indirect]
  constructor <;> simp [doubleOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    h.count, h.one, h.acc, step]

theorem power_exact (room : 256 < W.hi) (arg : s 218 = (u : ℤ)) (wide : u+1 ≤ (W.env 0).width) :
    ∃ a, Traced W powerText s a (powerTicks u) powerWrites (powerLog u) ∧ a 221 = 2^u := by
  obtain ⟨a, init, first⟩ := power_init room arg wide
  have bound : u.size ≤ (W.env 0).width :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (Nat.le_of_succ_le wide)
  obtain ⟨b, loop, done⟩ := loop_trace (reg := 21) (I := Doubling u)
    (b := block doubleOps) (cost := fun k => k*(2+3)+3) (f := fun _ => [none,none])
    room (by decide : ctl ∈ powerWrites) bound rfl
    (fun _ _ h => h.count) (fun _ _ h => h.control) (by
      intro i m h
      obtain ⟨v, runStep, inv⟩ := double_step room wide i.isLt h
      exact ⟨v, 2, runStep, inv, by omega⟩) first
  exact ⟨b, init.seq loop, done.acc⟩

theorem threshold_exact (room : 256 < W.hi) (arg : s 218 = (u : ℤ)) (scale : s 217 = e)
    (he : bits e ≤ w) (wide : 2*(w+(u+1)) ≤ (W.env 0).width) :
    ∃ a, Traced W thresholdText s a (powerTicks u + 2) powerWrites
      (powerLog u ++ [none,none]) ∧ a 221 = threshold e u := by
  obtain ⟨a, path, val⟩ := power_exact room arg (by omega)
  have factor := (path.frame 217 (by decide)).trans scale
  have wh := scaled_bits he u
  have wr := radius_bits u
  have safe : safeBlock W squareOps a := by
    simp [squareOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, val, factor]
    omega
  have wrt : writesIn powerWrites squareOps a := by
    simp [squareOps, writesIn, Named.Op.lower, writeAddress, powerWrites]
  have sq : Traced W (block squareOps) a (evalBlock squareOps a) 2 powerWrites [none,none] := by
    refine ⟨ExactRun.ofBlock _ safe wrt, rfl, ?_⟩
    apply Observed.ops _ (by simp [squareOps, Named.Op.lower])
    simp [squareOps, blockLog, Named.Op.lower, instruction, indirect]
  refine ⟨_, path.seq sq, ?_⟩
  simp [squareOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, factor, val,
    threshold, pow_two]

#print axioms power_exact
#print axioms threshold_exact
#print axioms power_init
#print axioms Doubling.control
#print axioms double_step

end CVPRelease.ClipRAM
