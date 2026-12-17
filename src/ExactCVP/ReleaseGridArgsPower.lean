import ExactCVP.ReleaseGridArgsModel

/-!
# Exact execution of the doubling loop

A countdown is a data word. No relation between the exponent and the
address range is needed. The accumulator has value 2^a after a doublings.
-/

namespace CVPRelease.GridArgs

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open Edge (ExactRun)
open Spec (Basis Coeff)
open CVP.Parameters (Schedule hot cold labels table)

variable {W : Window} {j a e : ℕ} {s : Memory}

def powerWrites : Finset ℕ := {129,130,256}

theorem double_exact (room : 256 < W.hi) (wide : a+j+2 ≤ (W.env 0).width)
    (one : s 128 = 1) (left : s 129 = ((j+1 : ℕ) : ℤ)) (acc : s 130 = ((2^a : ℕ) : ℤ)) :
    ∃ v, ExactRun W (block doubleOps) s v 2 powerWrites ∧
      v 128 = 1 ∧ v 129 = (j : ℤ) ∧ v 130 = ((2^(a+1) : ℕ) : ℤ) := by
  have count := GridRAM.nat_fit (by omega : j+1 ≤ (W.env 0).width)
  have scale : bits ((2^a : ℕ) : ℤ) ≤ (W.env 0).width := by
    rw [Setup.bits_nat, Nat.size_pow]
    omega
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at count scale
  refine ⟨_, ExactRun.ofBlock doubleOps ?_ ?_, ?_⟩
  · simp [doubleOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      operands, memoryAddresses, Finsupp.update_apply, left, one, acc,
      count, scale, show bits (1:ℤ) = 1 from rfl]
    omega
  · simp [doubleOps, writesIn, Named.Op.lower, writeAddress, powerWrites]
  · simp [doubleOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, left,
      one, acc, pow_succ, mul_two]

theorem loop_exact (room : 256 < W.hi) (wide : a+j+1 ≤ (W.env 0).width)
    (one : s 128 = 1) (left : s 129 = (j : ℤ)) (acc : s 130 = ((2^a : ℕ) : ℤ)) :
    ∃ v, ExactRun W (.whilePos r[129] (block doubleOps)) s v (5*j+3) powerWrites ∧
      v 129 = 0 ∧ v 130 = ((2^(a+j) : ℕ) : ℤ) ∧ v 256 = 1 := by
  have ctrl : ctl ∈ powerWrites := by decide
  have small : bits (s 129) ≤ (W.env 0).width := by
    rw [left]
    exact GridRAM.nat_fit (by omega)
  induction j generalizing a s with
  | zero =>
    have off : ¬0 < s 129 := by omega
    refine ⟨s.update ctl 1, ⟨Steps.whileDone off room small,
      (SameOutside.refl powerWrites s).update ctrl 1, prefixIn_whileDone off ctrl⟩, ?_⟩
    simp [Finsupp.update_apply, show ctl = 256 from rfl, left, acc]
  | succ j ih =>
    have on : 0 < s 129 := by omega
    obtain ⟨u, step, one', left', acc'⟩ := double_exact room (by omega : a+j+2 ≤ _) one left acc
    have nextOne : u.update ctl 1 128 = 1 := by
      simp [Finsupp.update_apply, show ctl = 256 from rfl, one']
    have nextLeft : u.update ctl 1 129 = (j : ℤ) := by
      simp [Finsupp.update_apply, show ctl = 256 from rfl, left']
    have nextAcc : u.update ctl 1 130 = ((2^(a+1) : ℕ) : ℤ) := by
      simp [Finsupp.update_apply, show ctl = 256 from rfl, acc']
    have nextSmall : bits (u.update ctl 1 129) ≤ (W.env 0).width := by
      rw [nextLeft]
      exact GridRAM.nat_fit (by omega)
    obtain ⟨v, tail, done⟩ := ih (a := a+1) (by omega) nextOne nextLeft nextAcc nextSmall
    rw [show 5*(j+1)+3 = 1+2+2+(5*j+3) by omega, show a+(j+1) = a+1+j by omega]
    exact ⟨v, ⟨Steps.whileMore on room small step.steps tail.steps,
      (step.frame.update ctrl 1).trans tail.frame,
      prefixIn_whileMore on ctrl step.steps step.writes tail.writes⟩, done⟩

/-- Initialize the accumulator unconditionally, including for exponent zero. -/
theorem power_exact (room : 256 < W.hi) (wide : e+1 ≤ (W.env 0).width)
    (one : s 128 = 1) (left : s 129 = (e : ℤ)) :
    ∃ v, ExactRun W power s v (5*e+4) powerWrites ∧
      v 129 = 0 ∧ v 130 = ((2^e : ℕ) : ℤ) ∧ v 256 = 1 := by
  let start : Ops := [.const r[130] 1]
  have init : ExactRun W (block start) s (evalBlock start s) 1 powerWrites := by
    refine ExactRun.ofBlock start ?_ ?_
    · simp [start, safeBlock, safeOp, Named.Op.lower, instruction, operands, memoryAddresses,
        show bits (1:ℤ) = 1 from rfl]
      omega
    · simp [start, writesIn, Named.Op.lower, writeAddress, powerWrites]
  have fill : evalBlock start s 130 = ((2^0 : ℕ) : ℤ) := by
    simp [start, evalBlock, Named.Op.lower, eval, Finsupp.update_apply]
  have kept : evalBlock start s 129 = (e : ℤ) := by
    simp [start, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, left]
  obtain ⟨v, loop, done⟩ := loop_exact room (a := 0) (j := e) (by omega)
    ((init.frame 128 (by decide)).trans one) kept fill
  rw [Nat.zero_add] at done
  rw [show 5*e+4 = 1+(5*e+3) by omega]
  exact ⟨v, init.seq loop, done⟩

#print axioms power
#print axioms power_exact

end CVPRelease.GridArgs
