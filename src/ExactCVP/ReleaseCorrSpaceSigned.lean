import ExactCVP.ReleaseCorrSpaceBoundary

/-! # Signed regression with a reversed target pointer and overlapping inputs -/

namespace CVPRelease.CorrSpace

open LinftySVP.Algorithm (Memory Instr Program State run)
open LinftySVP.Algorithm.Structured (At)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open CVPBase.Distance (clear denominator)
open CorrInit (clearedMatrix clearedTarget moveWords)

private def sample : Plan := ⟨300, 270, 310, 0, 312, 316⟩
private noncomputable def basis : Basis 1 2 := Matrix.of fun _ => ![-1/2, 1/3]
private noncomputable def goal : Fin 1 → ℚ := fun _ => 5/4
private def repeated : Coeff 2 := ![-7, 6]
private def tailRows : List (Coeff 2) := [![11, -4], repeated]
private def moves : List (Coeff 2) := repeated :: tailRows

private theorem sample_words :
    clearedMatrix basis goal = [-12, 8] ∧ clearedTarget basis goal = [30] ∧
    moveWords moves = [-7, 6, 11, -4, -7, 6] ∧ moveWords tailRows = [11, -4, -7, 6] := by
  norm_num [clearedMatrix, clearedTarget, moveWords, zm, clear, denominator, Fin.prod_univ_two,
    basis, goal, moves, tailRows, repeated, List.ofFn_succ]

private theorem sample_entry (old : Memory) :
    ∃ u, Entry sample basis goal moves tailRows u ∧ ∀ i, 316 ≤ i → u i = old i := by
  obtain ⟨a, regs, fa⟩ := supply_args old sample 1 2 3 2
  obtain ⟨b, mat, fb⟩ := supply_words a 300 [-12, 8]
  obtain ⟨c, tar, fc⟩ := supply_words b 270 [30]
  obtain ⟨d, mov, fd⟩ := supply_words c 310 [-7, 6, 11, -4, -7, 6]
  have bounds : Bounds sample 1 2 moves.length tailRows.length := by constructor <;> decide
  have args : Args sample 1 2 moves.length tailRows.length d := by
    refine regs.keep ?_
    intro i lo hi
    rw [fd _ (by rw [mem_rg]; omega), fc _ (by rw [mem_rg]; omega),
      fb _ (by rw [mem_rg]; omega)]
  obtain ⟨x, y, l, r⟩ := sample_words
  refine ⟨d, entry_iff.mpr ⟨bounds, args_iff.mp args, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [x]
    change WordsAt d 300 [-12,8]
    exact wordsAt_frame (wordsAt_frame mat fc (by decide)) fd (by decide)
  · rw [y]
    exact wordsAt_frame tar fd (by decide)
  · rw [l]
    exact mov
  · rw [r]
    exact (wordsAt_cons.mp (wordsAt_cons.mp mov).2).2
  · intro i hi
    simp only [List.length_cons, List.length_nil] at fb fc fd
    rw [fd _ (by rw [mem_rg]; omega), fc _ (by rw [mem_rg]; omega),
      fb _ (by rw [mem_rg]; omega), fa _ (by rw [mem_rg]; omega)]

/-- Denominator 24 gives the words -12, 8 and 30. The roots are the
last two move rows. All output slots, both gap words, the old cap in
28 and arbitrary memory at the new frontier survive every prefix. -/
theorem signed_overlap_test (old : Memory) (clock peak : ℕ) :
    let P := List.replicate 19 (.halt : Instr) ++ spaceProgram 19
    ∃ s z : State, s.pc = 19 ∧ s.time = clock ∧ s.peak = peak ∧
      s.mem 122 = 300 ∧ s.mem 123 = 270 ∧ s.mem 127 = 312 ∧
      run P 117 s = PMF.pure z ∧ z.pc = 85 ∧ z.halted = false ∧
      WordsAt z.mem 100 [1, 2, 320, 344, 346, 349, 3, 0, 312, 2, 316, 355] ∧
      WordsAt z.mem 344 [-12, 8, 30] ∧
      WordsAt z.mem 349 [-7, 6, 11, -4, -7, 6] ∧
      WordsAt z.mem 312 [11, -4, -7, 6] ∧
      (∀ i, 316 ≤ i → s.mem i = old i) ∧
      ∀ j ≤ 117, ∀ v ∈ (run P j s).support, v.mem 28 = s.mem 28 ∧
        ∀ i, (316 ≤ i ∧ i < 344) ∨ (347 ≤ i ∧ i < 349) ∨ 355 ≤ i → v.mem i = old i := by
  intro P
  obtain ⟨u, h, fr⟩ := sample_entry old
  let s : State := ⟨19, u, false, clock, peak⟩
  have place : At P 19 (spaceProgram 19) := Correction.at_pad _ _
  obtain ⟨z, e⟩ := space_placed (s := s) h rfl place
  have ⟨regs, _, mat, tar, mov, row⟩ := e.output.words
  obtain ⟨x, y, l, r⟩ := sample_words
  rw [x] at mat
  rw [y] at tar
  rw [l] at mov
  rw [r] at row
  refine ⟨s, z, rfl, rfl, rfl, h.args.matrix, h.args.target, h.args.input, e.law, e.pc,
    e.live, regs, ?_, mov, row, fr, ?_⟩
  · exact wordsAt_cons.mpr ⟨(wordsAt_cons.mp mat).1,
      wordsAt_cons.mpr ⟨(wordsAt_cons.mp (wordsAt_cons.mp mat).2).1, tar⟩⟩
  · intro j hj v hv
    have same := e.writes.frame j hj v hv
    refine ⟨same _ (by rw [mem_writes]; decide), fun i hi => (same _ ?_).trans
      (fr _ (by omega))⟩
    rw [mem_writes]
    change ¬(((8 ≤ i ∧ i < 14) ∨ i = 256) ∨ (100 ≤ i ∧ i < 112) ∨
      (344 ≤ i ∧ i < 347) ∨ (349 ≤ i ∧ i < 355))
    omega

#print axioms signed_overlap_test

end CVPRelease.CorrSpace
