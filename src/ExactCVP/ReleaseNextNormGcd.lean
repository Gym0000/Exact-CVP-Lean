import ExactCVP.ReleaseNextNormBoundary

/-! # Physical cancellations on proper cuts -/

namespace CVPRelease.NextNorm

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPBase (gsLengthSq)
open GramCore (Data Column)
open GramRebase (cache)
open Spec (Basis)
open LevelReuse (Cache)
open PickScan (Fraction pivots)
open WindowStep (cut Input Room window allowance)
open WarmTargets (PairAt)
open ExpLoop (Exact)
open FasterSVP.GDD26.Lib.Binary (gcdIterations gcdIterations_le_size)

open WindowStep (testC testData)
open FasterSVP.GDD26.Lib.Binary (gcdIterations_step gcdIterations_zero)

theorem two_rounds : coreFuel 4590140221349295147712512 186624 = 25 ∧
    armFuel 4590140221349295147712512 186624 = 32 := by
  have eq : gcdIterations 4590140221349295147712512 186624 = 2 := by
    rw [gcdIterations_step _ _ (by decide),
      show 4590140221349295147712512 % 186624 = 62208 by decide,
      gcdIterations_step _ _ (by decide), show 186624 % 62208 = 0 by decide,
      gcdIterations_zero]
  unfold armFuel coreFuel
  change 1 + (7 + (6*gcdIterations 4590140221349295147712512 186624 + 3 + 2)) = 25 ∧
    1 + (2 + ((1 + (7 + (6*gcdIterations 4590140221349295147712512 186624 + 3 + 2))) + 2)) + 2 = 32
  rw [eq]
  decide

/-- The dyadic term wins strictly despite a signed, unreduced input.
The remainder is 62208, followed by zero. The reduced denominator is 3. -/
theorem nontrivial_gcd (dirty : Memory) (after : Program) :
    let P := testHost after
    ∃ entry mid src dst z : State, entry.pc = 7 ∧
      Input 257 1 testC ⟨-2048,-6⟩ entry.mem ∧ (∀ r ∈ writes, entry.mem r = dirty r) ∧
      run P 695 entry = PMF.pure mid ∧ mid.pc = 161 ∧ mid.mem 55 = 0 ∧
      mid.mem 56 = 4590140221349295147712512 ∧ mid.mem 57 = 186624 ∧
      run P 698 entry = PMF.pure src ∧ src.pc = 164 ∧
      At P 164 (fragment ctl (lowered Scalar.normCore) 164) ∧
      src.mem 20 = mid.mem 56 ∧ src.mem 21 = mid.mem 57 ∧
      run P 25 src = PMF.pure dst ∧ dst.pc = 194 ∧
      dst.mem 20 = 73786976294838206464 ∧ dst.mem 21 = 3 ∧
      run P 727 entry = PMF.pure z ∧ z.pc = 198 ∧ z.halted = false ∧
      WordsAt z.mem 50 [1,0,0,0,281474976710656] ∧
      z.mem 55 = 0 ∧ z.mem 33 = 62208 ∧ z.mem 56 = 73786976294838206464 ∧ z.mem 57 = 3 ∧
      z.mem 212 = -2048 ∧ z.mem 213 = -6 ∧ CacheRAM.Materialized 257 testC z.mem := by
  intro P
  let xs := Pick.suffixData testData 1
  let s : ℚ := Pick.fraction 1024 3
  obtain ⟨entry, z, pc, _, input, keep, paid⟩ :=
    fixture (p := ⟨-2048,-6⟩) dirty after (by decide : 1 ≤ 2)
      (by decide : (0 : ℚ) < Pick.fraction 1024 3) (by rw [Pick.fraction_eq _ _ (by decide)]; norm_num)
  obtain ⟨mid, br⟩ := paid.actual
  let ht : cut xs s 2 < 2-1 := by unfold xs s; decide
  obtain ⟨flag, src, dst, call⟩ := br.taken ht
  have count : WindowStep.fuel xs s 2 = 695 := by unfold xs s; decide
  have reached : run P 695 entry = PMF.pure mid := count ▸ br.original.execution.span.run
  have here : mid.pc = 161 := by rw [br.site, pc]
  have site : src.pc = 164 := by rw [call.site, here]
  obtain ⟨x, y⟩ := br.original.output.pair ht
  have num : mid.mem 56 = 4590140221349295147712512 := x.trans (by unfold ht xs s; decide)
  have den : mid.mem 57 = 186624 := y.trans (by unfold ht xs s; decide)
  have core := call.work.span.run
  rw [num, den, two_rounds.1] at core
  have word : (nextValue xs s ht).num = 73786976294838206464 ∧
      (nextValue xs s ht).den = 3 := by unfold ht xs s; decide
  have words := paid.output.words.1
  rw [show PickLoop.resultWords (Pick.suffixData testData 1) (Pick.fraction 1024 3) 2 =
    [1,0,0,0,281474976710656] by decide] at words
  have dd : ((nextValue xs s ht).den : ℤ) = 3 := by rw [word.2]; rfl
  have runSrc : run P 698 entry = PMF.pure src := by
    rw [show 698 = 695+3 from rfl, LinftySVP.Algorithm.run_add, reached, PMF.pure_bind, call.enter]
  have runDst : run P 723 entry = PMF.pure dst := by
    rw [show 723 = 698+25 from rfl, LinftySVP.Algorithm.run_add, runSrc, PMF.pure_bind, core]
  have runZ : run P 727 entry = PMF.pure z := by
    rw [show 727 = 723+4 from rfl, LinftySVP.Algorithm.run_add, runDst, PMF.pure_bind, call.finish]
  have finish := paid.output.pair ht
  exact ⟨entry, mid, src, dst, z, pc, input, keep, reached, here, flag, num, den, runSrc,
    site, site ▸ call.code, call.num, call.den, core, by rw [call.returnPC, here],
    call.pair.num.trans word.1, call.pair.den.trans dd, runZ,
    by rw [paid.execution.pc, pc, text_size], paid.execution.live, words,
    (paid.output.proper ht).1, (paid.output.gcd ht).trans (by unfold ht xs s; decide),
    finish.num.trans word.1, finish.den.trans dd, paid.output.input.num, paid.output.input.den,
    paid.output.input.resident⟩

/-- The pivot wins at s=1. At s=256 the two alternatives are equal,
and at s=512 the dyadic term wins. Every case keeps the first minimizer. -/
theorem max_cases (dirty : Memory) (after : Program) (s : ℕ)
    (cases : s = 1 ∨ s = 256 ∨ s = 512) :
    let P := testHost after
    ∃ entry z : State, Input 257 1 testC ⟨(s : ℤ)*5,5⟩ entry.mem ∧
      run P 721 entry = PMF.pure z ∧
      WordsAt z.mem 50 [1,0,0,0,281474976710656] ∧ z.mem 55 = 0 ∧
      z.mem 56 = (if s = 512 then 36893488147419103232 else 18446744073709551616) ∧
      z.mem 57 = 1 ∧ z.mem 33 = 129600 := by
  intro P
  obtain ⟨entry, z, _, _, x, _, paid⟩ := fixture (p := ⟨(s : ℤ)*5,5⟩) dirty after
    (by decide : 1 ≤ 2) (show (0:ℚ) < s by rcases cases with rfl | rfl | rfl <;> norm_num)
    (by norm_num)
  have ht : cut (Pick.suffixData testData 1) s 2 < 2-1 := by
    rcases cases with rfl | rfl | rfl <;> norm_num only [Nat.cast_ofNat] <;> decide
  have count : WindowStep.fuel (Pick.suffixData testData 1) s 2 = 695 := by
    rcases cases with rfl | rfl | rfl <;> norm_num only [Nat.cast_ofNat] <;> decide
  have tail : tailFuel testC 1 ⟨(s : ℤ)*5,5⟩ (Pick.suffixData testData 1) s = 26 := by
    rw [tailFuel, dite_eq_left ht]
    dsimp only
    rw [armFuel_eq, gcdIterations_step _ _ (by
      rcases cases with rfl | rfl | rfl <;> decide +revert)]
    have rem : (raw testC 1 ⟨(s : ℤ)*5,5⟩ (Pick.suffixData testData 1) s ht).num.natAbs %
        (raw testC 1 ⟨(s : ℤ)*5,5⟩ (Pick.suffixData testData 1) s ht).den.natAbs = 0 := by
      rcases cases with rfl | rfl | rfl <;> decide +revert
    rw [rem, gcdIterations_zero]
  have pair := paid.output.pair ht
  refine ⟨entry, z, x, ?_, ?_, (paid.output.proper ht).1, pair.num.trans ?_,
    pair.den.trans ?_, (paid.output.gcd ht).trans ?_⟩
  · have path := paid.execution.span.run
    rwa [fuel, count, tail] at path
  · have w := paid.output.words.1
    rw [show PickLoop.resultWords (Pick.suffixData testData 1) s 2 = [1,0,0,0,281474976710656]
      by rcases cases with rfl | rfl | rfl <;> decide] at w
    exact w
  all_goals clear pair; rcases cases with rfl | rfl | rfl <;> decide +revert

#print axioms two_rounds
#print axioms nontrivial_gcd
#print axioms max_cases

end CVPRelease.NextNorm
