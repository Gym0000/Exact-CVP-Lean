import ExactCVP.ReleaseWindowStepTests

/-! # Both arms of the successor maximum and a nonempty terminal cut -/

namespace CVPRelease.WindowStep

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Random (bits_mul_le)
open CVPBase
open GramCore (Data Column)
open GramRebase (cache)
open CacheRAM (Materialized diagonals predecessors denominator)
open Spec (Basis)
open LevelReuse (Cache)
open PickScan (Fraction Represents Arrays pivots power fourth scaled)
open ExpLoop (Exact)


/-- An exact unscaled equality of the two alternatives, then a strict
win for the dyadic term. In both cases one pivot remains. -/
theorem branch_values :
    let xs := Pick.suffixData testData 1
    let g := testData 1
    cut xs 256 2 = 0 ∧ cut xs 512 2 = 0 ∧
    Pick.choose xs 256 2 = 1 ∧ Pick.choose xs 512 2 = 1 ∧
    Pick.wSq 256 2 1 = Pick.rescale g 1 64 ∧
    Pick.rescale g 1 64 < Pick.wSq 512 2 1 ∧
    fuel xs 256 2 = 695 ∧ fuel xs 512 2 = 695 := by decide

/-- Check the returned quotient and the common denominator both at
equality and when the dyadic term is strictly greater. -/
theorem max_branches (dirty : Memory) :
    ∀ v : ℕ, v = 256 ∨ v = 512 →
    ∃ entry z : State,
      Input 257 1 testC ⟨(v : ℤ)*5,5⟩ entry.mem ∧
      run (testHost []) 695 entry = PMF.pure z ∧ z.mem 55 = 0 ∧
      (z.mem 56 : ℚ) / z.mem 57 = Pick.wSq v 2 1 ∧
      z.mem 57 = 129600 ∧ 0 < z.mem 56 := by
  intro v hv
  obtain ⟨entry,z,_,_,input,_,paid⟩ :=
    test_run (p := ⟨(v:ℤ)*5,5⟩) dirty (List.replicate 7 .halt) []
      (by decide : 1 ≤ 2) (by rcases hv with rfl | rfl <;> norm_num : (0:ℚ) < v)
      (by norm_num)
  have ht : cut (Pick.suffixData testData 1) v 2 < 2-1 := by
    rcases hv with rfl | rfl <;> norm_num only [Nat.cast_ofNat] <;> decide
  have result := paid.output.result.some ht
  have count : fuel (Pick.suffixData testData 1) v 2 = 695 := by
    rcases hv with rfl | rfl
    · simpa only [Nat.cast_ofNat] using branch_values.2.2.2.2.2.2.1
    · simpa only [Nat.cast_ofNat] using branch_values.2.2.2.2.2.2.2
  refine ⟨entry,z,input,?_,?_,result.2.2.2.2.trans ?_,?_,result.2.2.1⟩
  · rw [← count]
    exact paid.execution.span.run
  · rw [paid.output.result.stop, ite_eq_left ht]
  · have eq : cut (Pick.suffixData testData 1) v 2 = 0 := by omega
    rw [show (⟨cut (Pick.suffixData testData 1) v 2, ht⟩ : Fin (2-1)) = ⟨0,by decide⟩
      from Fin.ext eq]
    rcases hv with rfl | rfl <;> norm_num only [Nat.cast_ofNat] <;> decide
  · rw [(paid.output.pair ht).2]
    change (5:ℤ)*5*(_ * 3 * 3 * (16 * 2 * 2)) = 129600
    change (5:ℤ)*5*(testC.before _ * 3 * 3 * (16 * 2 * 2)) = 129600
    have eq : Pick.offset (m := 2) 1 ⟨cut (Pick.suffixData testData 1) v 2, ht⟩ = 1 := by
      apply Fin.ext
      simp only [Pick.offset]
      change 1 + _ = 1
      omega
    rw [eq, test_pivots.2.2.2]
    norm_num

/-- The first upper test passes at equality, so candidate two strictly
improves the gap and selects the entire nonempty suffix. -/
theorem nonempty_full_values :
    let xs := Pick.suffixData testData 1
    Pick.gap xs 1024 2 1 = 1 ∧ Pick.gap xs 1024 2 2 = 0 ∧
    PickLoop.resultWords xs 1024 2 = [2,1,1,0,↑(power 2 2)] ∧
    cut xs 1024 2 = 1 ∧ fuel xs 1024 2 = 679 := by decide

theorem nonempty_full (dirty : Memory) :
    ∃ entry z last : State, Input 257 1 testC ⟨2048,2⟩ entry.mem ∧
      run (testHost []) 679 entry = PMF.pure z ∧ run (testHost []) 674 entry = PMF.pure last ∧
      Chunks.Follows (testHost []) last [none,none,none,none,none] ∧
      WordsAt z.mem 50 [2,1,1,0,↑(power 2 2)] ∧ z.mem 55 = 1 ∧
      z.mem 56 = dirty 56 ∧ z.mem 57 = dirty 57 := by
  obtain ⟨entry,z,_,_,input,keep,paid⟩ :=
    test_run (p := ⟨2048,2⟩) dirty (List.replicate 7 .halt) []
      (by decide : 1 ≤ 2) (by decide : (0:ℚ) < 1024) (by norm_num)
  obtain ⟨_,last,tr⟩ := paid.actual
  obtain ⟨_,_,words,eq,f⟩ := nonempty_full_values
  obtain ⟨x,y⟩ := paid.output.skipped eq
  refine ⟨entry,z,last,input,?_,?_,tr.exhausted eq,?_,?_,
    x.trans (keep _ (by simp [mem_writes])),y.trans (keep _ (by simp [mem_writes]))⟩
  · rw [← f]
    exact paid.execution.span.run
  · rw [show 674 = 15 + PickLoop.fuel (Pick.suffixData testData 1) 1024 2 by decide]
    exact tr.endRun
  · rw [← words]
    exact paid.output.chosen.answer.words.1
  · rw [paid.output.result.stop, eq]
    decide

#print axioms max_branches
#print axioms nonempty_full

end CVPRelease.WindowStep
