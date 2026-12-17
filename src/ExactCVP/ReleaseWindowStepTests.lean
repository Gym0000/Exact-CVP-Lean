import ExactCVP.ReleaseWindowStepFixture

/-! # Boundary executions at a nonzero PC -/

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


/-- At offset one both candidates have zero gap, but their cuts differ.
The second pivot divided by 64 wins the successor comparison. -/
theorem tie_values :
    let xs := Pick.suffixData testData 1
    (Pick.lowerCut xs 1 2 1).val = 0 ∧ (Pick.upperCut xs 1 2 1).val = 0 ∧
    (Pick.lowerCut xs 1 2 2).val = 1 ∧ (Pick.upperCut xs 1 2 2).val = 1 ∧
    PickLoop.resultWords xs 1 2 = [1,0,0,0,281474976710656] ∧
    fuel xs 1 2 = 695 := by decide

def testHost (after : Program) := host (List.replicate 7 .halt) after

/-- The old scratch can include an arbitrary stop bit and power. D is
three and the variance is supplied as the two signed words -9 and -9. -/
theorem tie_run (dirty : Memory) (after : Program) :
    let P := testHost after
    ∃ entry z : State, entry.pc = 7 ∧ entry.halted = false ∧
      Input 257 1 testC ⟨-9,-9⟩ entry.mem ∧ (∀ r ∈ writes, entry.mem r = dirty r) ∧
      run P 695 entry = PMF.pure z ∧ z.pc = 161 ∧ z.halted = false ∧
      WordsAt z.mem 50 [1,0,0,0,281474976710656] ∧ z.mem 55 = 0 ∧
      z.mem 56 = 7745861623526935561764864 ∧ z.mem 57 = 419904 ∧
      (z.mem 56 : ℚ) / z.mem 57 = 18446744073709551616 ∧
      Materialized 257 testC z.mem ∧
      Placed 257 1 testC ⟨-9,-9⟩ (Pick.suffixData testData 1) 1 P entry z 161 := by
  intro P
  obtain ⟨entry,z,pc,live,input,keep,paid⟩ := test_run (p := ⟨-9,-9⟩) dirty
    (List.replicate 7 .halt) after (by decide : 1 ≤ 2) (by decide : (0:ℚ) < 1) (by norm_num)
  have out := paid.output
  have path := paid.execution.span.run
  have words := out.chosen.answer.words.1
  obtain ⟨_,_,_,_,w,f⟩ := tie_values
  rw [w] at words
  rw [f] at path
  let ht : cut (Pick.suffixData testData 1) 1 2 < 2-1 := by decide
  have result := out.result.some ht
  obtain ⟨num,den⟩ := out.pair ht
  refine ⟨entry,z,pc,live,input,keep,path,?_,paid.execution.live,words,?_,
    num.trans (by unfold ht; decide), den.trans (by unfold ht; decide),
    result.2.2.2.2.trans (by unfold ht; decide),
    out.chosen.input.resident,paid⟩
  · rw [paid.execution.pc, pc, text_size]
    rfl
  · rw [out.result.stop, ite_eq_left ht]

/-- Lower scan equality at the first column requires the factor D².
With either unscaled variance or a strict comparison the first cut would be zero. -/
theorem zero_offset (dirty : Memory) :
    let s : ℚ := Pick.fraction 1 17179869184
    let xs := Pick.suffixData testData 0
    ∃ entry z : State, Input 257 0 testC ⟨3,51539607552⟩ entry.mem ∧
      run (host [] []) 961 entry = PMF.pure z ∧
      WordsAt z.mem 50 [1,1,1,0,281474976710656] ∧ z.mem 55 = 0 ∧
      z.mem 208 = 1391569403904 ∧
      Placed 257 0 testC ⟨3,51539607552⟩ xs s (host [] []) entry z 154 := by
  intro s xs
  obtain ⟨entry,z,_,_,input,_,paid⟩ := test_run (p := ⟨3,51539607552⟩) dirty [] []
    (by decide : 0 ≤ 2) (by decide : (0:ℚ) < Pick.fraction 1 17179869184)
    (by rw [Pick.fraction_eq _ _ (by decide)]; norm_num)
  have f : fuel xs s 2 = 961 := by unfold xs s; decide
  have w : PickLoop.resultWords xs s 2 = [1,1,1,0,281474976710656] := by unfold xs s; decide
  have ans := paid.output.chosen.answer
  refine ⟨entry,z,input,?_,?_,paid.output.result.stop.trans (by decide),
    ans.source.vn.trans (by decide),paid⟩
  · rw [← f]
    exact paid.execution.span.run
  · rw [← w]
    exact ans.words.1

/-- Empty suffix. All eight candidates still run with the original rank.
The final two words retain their arbitrary entry values. -/
theorem empty_run (dirty : Memory) (after : Program) :
    let P := testHost after
    ∃ entry z last : State, Input 257 2 testC ⟨6,4⟩ entry.mem ∧
      run P 410 entry = PMF.pure z ∧ run P 405 entry = PMF.pure last ∧
      Chunks.Follows P last [none,none,none,none,none] ∧
      WordsAt z.mem 50 [1,0,0,0,281474976710656] ∧
      z.mem 55 = 1 ∧ z.mem 56 = dirty 56 ∧ z.mem 57 = dirty 57 ∧ z.mem 45 = 8 := by
  intro P
  obtain ⟨entry,z,_,_,input,keep,paid⟩ := test_run (p := ⟨6,4⟩) dirty (List.replicate 7 .halt)
    after (by decide : 2 ≤ 2) (by norm_num : (0:ℚ) < 3/2) (by norm_num)
  obtain ⟨_, last, tr⟩ := paid.actual
  have eq : cut (Pick.suffixData testData 2) (3/2) 2 = 2-2 := by decide
  have ans := paid.output.chosen.answer
  have path := paid.execution.span.run
  have stop := tr.endRun
  rw [show fuel (Pick.suffixData testData 2) (3/2) 2 = 410 by decide] at path
  rw [show 15 + PickLoop.fuel (Pick.suffixData testData 2) (3/2) 2 = 405 by decide] at stop
  obtain ⟨x,y⟩ := paid.output.skipped eq
  refine ⟨entry,z,last,input,path,stop,tr.exhausted eq,?_,paid.output.result.stop.trans (by decide),
    x.trans (keep _ (by simp [mem_writes])), y.trans (keep _ (by simp [mem_writes])),
    ans.final.count.trans (by decide)⟩
  rw [show [1,0,0,0,281474976710656] =
    PickLoop.resultWords (Pick.suffixData testData 2) (3/2) 2 by decide]
  exact ans.words.1

#print axioms tie_run
#print axioms zero_offset
#print axioms empty_run

end CVPRelease.WindowStep
