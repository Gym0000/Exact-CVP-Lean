import ExactCVP.ReleaseSparsePairsTest

/-! # Boundary runs with arbitrary incoming memory -/

namespace CVPRelease.SparsePairs

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog)

namespace Test

/-- Neither order of the empty product reads the other three rows. The two
answer slots initially have arbitrary contents. Register 34 in the minimum
loop remains unchanged, and both zero-length tables end at the answer base. -/
theorem empty_sides (s : LinftySVP.Algorithm.Memory) (u v : ℕ)
    (side : (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0)) :
    let d := packed 258 1 2 u v
    let a := descriptor s d 1 2 u v
    Runs (ScoreRAM.window 271 0 1 2) searchText a 38 (bypassWrites d 2) (fun b =>
      b 215 = 0 ∧ b 269 = 0 ∧ b 270 = 0 ∧ b 53 = 271 ∧ b 28 = 269 ∧ b 31 = 269 ∧
      b 34 = s 34 ∧ b 268 = s 268 ∧ b 271 = s 271) := by
  intro d a
  have fit : finish 258 1 2 u v ≤ 271 := by
    rcases side with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have lay : Layout (ScoreRAM.window 271 0 1 2) d 1 2 u v := packed_layout (by decide) fit
  have len : u ≤ 271 ∧ v ≤ 271 := by omega
  obtain ⟨b, path, vals, count, _, _, base, out, last, frame, keep⟩ :=
    bypass lay (descriptor_args s d 1 2 u v) (address_word len.1) (address_word len.2) (by omega)
  have loc : d.sums = 269 ∧ d.scores = 269 ∧ d.answer = 269 := by
    dsimp [d, packed]
    rcases side with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  rw [loc.1] at base
  rw [loc.2.1] at out
  rw [loc.2.2] at vals last
  apply path.runs
  refine ⟨count, vals 0, vals 1, last, base, out, ?_, ?_, ?_⟩
  · rw [keep]
    simp [descriptor, Finsupp.update_apply]
  · rw [frame 268 (by decide) (by rw [loc.2.2, mem_rg]; omega)]
    exact descriptor_high _ _ _ _ _ _ _ (by decide)
  · rw [frame 271 (by decide) (by rw [loc.2.2, mem_rg]; omega)]
    exact descriptor_high _ _ _ _ _ _ _ (by decide)

/-- Four logical zero-dimensional rows need zero sum words and four
distinct score words. The answer and coefficient cursors have zero stride. -/
theorem both_zero (s : LinftySVP.Algorithm.Memory) :
    let d := packed 258 0 0 2 2
    Runs (ScoreRAM.window 262 2 0 0) searchText (descriptor s d 0 0 2 2) 117 (searchWrites d 4 0)
      (fun b => b 215 = 4 ∧ b 33 = 0 ∧ b 220 = 0 ∧ b 28 = 258 ∧ b 31 = 262 ∧ b 53 = 262 ∧
        b 258 = 0 ∧ b 259 = 0 ∧ b 260 = 0 ∧ b 261 = 0 ∧ b 262 = s 262) := by
  intro d
  have lay : Layout (ScoreRAM.window 262 2 0 0) d 0 0 2 2 :=
    packed_layout (by decide) (by change finish 258 0 0 2 2 ≤ 262; decide)
  have input : Input d (0 : IntTable 0 0) 0 (0 : IntTable 2 0) (0 : IntTable 2 0) 0
      (descriptor s d 0 0 2 2) :=
    ⟨descriptor_args .., fun _ j => Fin.elim0 j, fun _ j => Fin.elim0 j, fun j => Fin.elim0 j,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have bounds : Bounds 0 2 (0 : IntTable 0 0) 0 (0 : IntTable 2 0) (0 : IntTable 2 0) 0 :=
    ⟨fun _ j => Fin.elim0 j, fun _ j => Fin.elim0 j, fun j => Fin.elim0 j,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, by decide⟩
  obtain ⟨b, path, r⟩ := search_exact lay input bounds (ScoreRAM.window_fits ..)
  obtain ⟨i, win, idx, value, _⟩ := r.scan.winner (by decide)
  have same (j : Fin (2*2)) :
      ScoreRAM.scores (0 : IntTable 0 0) 0 (rows (0 : IntTable 2 0) (0 : IntTable 2 0) 0) j = 0 :=
    by simp [ScoreRAM.scores, ScoreRAM.score]
  have first := constant_first (by decide) win (fun j => (same i).trans (same j).symm)
  have vals (j : Fin (2*2)) := (r.scan.scores j).trans (same j)
  apply path.runs
  refine ⟨r.count, by simpa [first] using idx, value.trans (same i), r.scan.sumEnd, r.scan.scoreEnd,
    r.scan.cursor.dest, vals 0, vals 1, vals 2, vals 3, ?_⟩
  exact (high_frame path.frame (j := 262) (by decide) (by simp [outputs, mem_rg, d, packed])).trans
    (descriptor_high _ _ _ _ _ _ _ (by decide))

noncomputable def rankTwo (s : LinftySVP.Algorithm.Memory) :=
  let a := (((s.update 258 (-4)).update 259 7).update 260 3).update 261 (-5)
  let b := (((a.update 262 1).update 263 0).update 264 2).update 265 (-3)
  descriptor b (packed 258 0 2 1 2) 0 2 1 2

/-- With zero ambient dimension the first pair still has to be copied.
The row stride is two, so the column and right-row indices both change. -/
theorem two_columns (s : LinftySVP.Algorithm.Memory) :
    let d := packed 258 0 2 1 2
    Runs (ScoreRAM.window 274 5 0 2) searchText (rankTwo s) 187 (searchWrites d 2 2)
      (fun b => b 266 = 1 ∧ b 267 = -1 ∧ b 268 = -1 ∧ b 269 = 4 ∧
        b 270 = 0 ∧ b 271 = 0 ∧ b 33 = 0 ∧ b 272 = 1 ∧ b 273 = -1 ∧ b 53 = 274) := by
  intro d
  let X : IntTable 1 2 := ![![-4,7]]
  let Y : IntTable 2 2 := ![![3,-5],![1,0]]
  let h : Coeff 2 := ![2,-3]
  have lay : Layout (ScoreRAM.window 274 5 0 2) d 0 2 1 2 :=
    packed_layout (by decide) (by change finish 258 0 2 1 2 ≤ 274; decide)
  have input : Input d (0 : IntTable 0 2) 0 X Y h (rankTwo s) := by
    refine ⟨descriptor_args .., ?_, ?_, ?_, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    · intro i j
      fin_cases i
      fin_cases j <;> simp [rankTwo, descriptor, Finsupp.update_apply, X, d, packed]
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [rankTwo, descriptor, Finsupp.update_apply, Y, d, packed]
    · intro j
      fin_cases j <;> simp [rankTwo, descriptor, Finsupp.update_apply, h, d, packed]
  have bounds : Bounds 3 5 (0 : IntTable 0 2) 0 X Y h := by
    refine ⟨?_, ?_, ?_, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by decide⟩
    · intro i j
      fin_cases i
      fin_cases j <;> decide
    · intro i j
      fin_cases i <;> fin_cases j <;> decide
    · intro j
      fin_cases j <;> decide
  obtain ⟨b, path, r⟩ := search_exact lay input bounds (ScoreRAM.window_fits ..)
  obtain ⟨i, win, idx, _, _, copy⟩ := r.scan.winner (by decide)
  have same (j : Fin (1*2)) : ScoreRAM.scores (0 : IntTable 0 2) 0 (rows X Y h) j = 0 :=
    by simp [ScoreRAM.scores, ScoreRAM.score]
  have first := constant_first (by decide) win (fun j => (same i).trans (same j).symm)
  rw [show i = 0 from Fin.ext first] at copy
  have vals (j : Fin (1*2)) := (r.scan.scores j).trans (same j)
  have z := r.scan.sums
  exact path.runs ⟨z 0 0, z 0 1, z 1 0, z 1 1, vals 0, vals 1, by simpa [first] using idx,
    copy 0, copy 1, r.scan.cursor.dest⟩

#print axioms empty_sides
#print axioms both_zero
#print axioms two_columns

end Test
end CVPRelease.SparsePairs
