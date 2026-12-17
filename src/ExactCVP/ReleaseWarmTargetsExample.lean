import ExactCVP.ReleaseWarmTargetsBoundary

/-!
# A placed regression case with concrete signed input and output words

The first and second query entries tie on the first two rows. The first row
cancels completely, the second has a negative selected sum, the third cancels
only in the first target, and the last starts from a negative target.
Columns zero and two are skipped by the actual tags 1,2,1,2.
-/

namespace CVPRelease.WarmTargets

open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Algorithm.LinkedBounds
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Algorithm renaming Program → Host, State → Cpu, run → executeFor,
  addressBits → addrBits, Memory → Mem, bits → wordBits
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec ActualTags

noncomputable def exampleB : Basis 4 4 :=
  !![1/3, 1/3, -1/2, -1/3;
     -1/2, -1/2, 1/7, -1/3;
     1/3, 1/3, 1/7, 1/3;
     -2/5, 1/2, 0, 1/6]

noncomputable def exampleT : Fin 4 → ℚ := ![0, 0, 1/3, -2/5]

def exampleTape : Fin 4 → Bool := ![false, true, false, true]

def exampleFields : List ℤ :=
  [1,3, 1,3, -1,2, -1,3, -1,2, -1,2, 1,7, -1,3,
   1,3, 1,3, 1,7, 1,3, -2,5, 1,2, 0,1, 1,6, 0,1, 0,1, 1,3, -2,5]

theorem example_widths : Widths 3 exampleB exampleT := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Fits, exampleB] <;> decide
  · intro i
    fin_cases i <;> norm_num [Fits, exampleT] <;> decide

theorem example_input : fractions (rows exampleB) ++ fractions (List.ofFn exampleT) =
    exampleFields := by
  norm_num [fractions, rows, List.ofFn_succ, exampleB, exampleT, exampleFields]

theorem example_queries :
    queries exampleB exampleT exampleTape =
      (![0, 5/12, 0, -11/15], ![0, 5/12, -1/3, -1/3]) := by
  rw [queries_eq]
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    norm_num [Twice.shifted, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, exampleB,
      exampleT, bitLift, exampleTape]

theorem example_output :
    fractions (List.ofFn (queries exampleB exampleT exampleTape).1) ++
    fractions (List.ofFn (queries exampleB exampleT exampleTape).2) =
      [0,1, 5,12, 0,1, -11,15, 0,1, 5,12, -1,3, -1,3] := by
  rw [example_queries]
  norm_num [fractions, List.ofFn_succ]

theorem example_data {s : Mem} (data : WordsAt s 258 exampleFields)
    (tags : WordsAt s 298 [1,2,1,2]) :
    Inputs s (packed 258 4 4) exampleB exampleT exampleTape := by
  rw [← example_input] at data
  apply packed_fields data
  intro i
  fin_cases i
  · exact tags 0
  · exact tags 1
  · exact tags 2
  · exact tags 3

/-- The final word at 317 is adjacent to arbitrary caller data at 318.
All intermediate states protect that data, with no scratch preconditions. -/
theorem example_placed {P : Host} {s : Cpu}
    (args : Regs s.mem (packed 258 4 4) 4 4)
    (data : WordsAt s.mem 258 exampleFields)
    (tags : WordsAt s.mem 298 [1,2,1,2])
    (live : s.halted = false) (here : At P s.pc (code s.pc)) :
    ∃ z j, j ≤ 2875 ∧ executeFor P j s = PMF.pure z ∧ z.pc = s.pc+111 ∧ z.halted = false ∧
      WordsAt z.mem 302 [0,1, 5,12, 0,1, -11,15, 0,1, 5,12, -1,3, -1,3] ∧
      z.mem 202 = 290 ∧ z.mem 203 = 298 ∧ z.mem 204 = 310 ∧ z.mem 205 = 318 ∧
      z.mem 207 = 0 ∧ ∀ k ≤ j, ∀ u ∈ (executeFor P k s).support, u.mem 318 = s.mem 318 := by
  obtain ⟨z, j, run⟩ := targets_placed (packed_layout (p := 258) (by decide) 4 4 3)
    example_widths args (example_data data tags) live here
  have actual := packed_result run.result
  rw [example_output] at actual
  have regs := run.result.regs
  refine ⟨z, j, run.bound, run.run_eq, run.pc, run.live, actual, regs.matrix, regs.target,
    regs.left, regs.right, regs.count, ?_⟩
  intro k hk u hu
  apply run.written.frame k hk u hu
  rw [mem_writes, mem_scratch, mem_computing, mem_folding]
  decide

private theorem realize_words (old : Mem) (p : ℕ) (xs : List ℤ) :
    ∃ s, WordsAt s p xs ∧ SameOutside (rg p xs.length) old s := by
  induction xs generalizing old p with
  | nil => exact ⟨old, wordsAt_nil _ _, SameOutside.refl _ _⟩
  | cons a xs ih =>
    obtain ⟨s, tail, fr⟩ := ih (old.update p a) (p+1)
    refine ⟨s, wordsAt_cons.mpr ⟨?_, tail⟩, ?_⟩
    · rw [fr p (by rw [mem_rg]; omega)]
      simp [Finsupp.update_apply]
    · intro i hi
      rw [List.length_cons, mem_rg] at hi
      rw [fr i (by rw [mem_rg]; omega)]
      simp [Finsupp.update_apply, show i ≠ p by omega]

/-- A concrete host and input witness. Only the ABI registers and inputs
are specified in the initial memory. In particular the old output words
and every scalar scratch word can have any initial magnitude. -/
theorem example_execution (old : Mem) :
    ∃ (s z : Cpu) (j : ℕ), s.pc = 0 ∧ s.halted = false ∧
      SameOutside (rg 200 8 ∪ rg 258 44) old s.mem ∧
      Regs s.mem (packed 258 4 4) 4 4 ∧ WordsAt s.mem 258 exampleFields ∧
      WordsAt s.mem 298 [1,2,1,2] ∧ j ≤ 2875 ∧ executeFor (code 0) j s = PMF.pure z ∧
      z.pc = 111 ∧ z.halted = false ∧
      WordsAt z.mem 302 [0,1, 5,12, 0,1, -11,15, 0,1, 5,12, -1,3, -1,3] ∧
      ∀ k ≤ j, ∀ u ∈ (executeFor (code 0) k s).support, u.mem 318 = old 318 := by
  obtain ⟨r, regs, fr⟩ := realize_words old 200 [298,4,258,290,302,310,old 206,4]
  obtain ⟨a, input, keep⟩ := realize_words r 258 (exampleFields ++ [1,2,1,2])
  have reg : Regs a (packed 258 4 4) 4 4 :=
    ⟨⟨(keep 200 (by rw [mem_rg]; omega)).trans (regs 0),
      (keep 201 (by rw [mem_rg]; omega)).trans (regs 1)⟩,
      (keep 202 (by rw [mem_rg]; omega)).trans (regs 2),
      (keep 203 (by rw [mem_rg]; omega)).trans (regs 3),
      (keep 204 (by rw [mem_rg]; omega)).trans (regs 4),
      (keep 205 (by rw [mem_rg]; omega)).trans (regs 5),
      (keep 207 (by rw [mem_rg]; omega)).trans (regs 7)⟩
  have unchanged : SameOutside (rg 200 8 ∪ rg 258 44) old a := fr.union_trans keep
  obtain ⟨data, tape⟩ := words_split.mp input
  let s := LinftySVP.Algorithm.init a
  obtain ⟨z, j, bound, run, pc, live, out, _, _, _, _, _, safe⟩ :=
    example_placed (s := s) (P := code 0) reg data tape rfl (At.self _)
  exact ⟨s, z, j, rfl, rfl, unchanged, reg, data, tape, bound, run, pc, live, out,
    fun k hk u hu => (safe k hk u hu).trans (unchanged 318 (by simp))⟩

#print axioms example_queries
#print axioms example_placed
#print axioms example_execution

end CVPRelease.WarmTargets
