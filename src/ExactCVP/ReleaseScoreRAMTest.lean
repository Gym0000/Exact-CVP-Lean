import ExactCVP.ReleaseScoreRAMBoundary

/-!
# Signed boundary example

The destination immediately follows the coefficients and ends at the
exclusive window limit. IDs 1 and 2 have identical coefficients. ID 3
has different coefficients with the same distance. The initial memory
outside the test input, including all score slots, is arbitrary.
-/

namespace CVPRelease.ScoreRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog loopLog_length)

namespace Test

def matrix : IntTable 2 2 := ![![-2,3], ![4,-1]]
def target : Fin 2 → ℤ := ![-1,2]
def candidates : IntTable 4 2 := ![![-1,2], ![1,0], ![1,0], ![0,0]]

theorem fit : FitsTable 3 matrix ∧ Fits 3 target ∧ FitsTable 3 candidates := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i
    fin_cases i <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide

theorem results : scores matrix target candidates = ![145,5,5,5] := by
  funext i
  fin_cases i <;> norm_num [scores, score, square, dot, Fin.sum_univ_two, matrix, target, candidates]

theorem layout : TableLayout (window 276 3 2 2) 258 262 264 272 2 2 4 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    apart_disjoint (.inl (by decide)), apart_disjoint (.inl (by decide)), apart_disjoint (.inl (by decide))⟩

noncomputable def data (s : Memory) : Memory :=
  let a := (((s.update 258 (-2)).update 259 3).update 260 4).update 261 (-1)
  let b := (a.update 262 (-1)).update 263 2
  let c := (((b.update 264 (-1)).update 265 2).update 266 1).update 267 0
  (((c.update 268 1).update 269 0).update 270 0).update 271 0

noncomputable def entry (s : Memory) : Memory :=
  let a := (((data s).update 210 2).update 211 2).update 212 258
  (((a.update 213 262).update 214 264).update 215 4).update 216 272

theorem input (s : Memory) : TableInput 258 262 264 272 matrix target candidates (entry s) := by
  refine ⟨⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩, ?_, ?_, ?_⟩
  all_goals try first
    | (intro i j; fin_cases i <;> fin_cases j)
    | (intro i; fin_cases i)
  all_goals norm_num [entry, data, Finsupp.update_apply, matrix, target, candidates]

theorem first {i : Fin 4} (win : Best (scores matrix target candidates) 4 i) : i = 1 := by
  rw [results] at win
  have min := win.minimal 1 (by decide)
  have tie := win.first 1 (by decide)
  fin_cases i
  · norm_num at min
  · rfl
  · norm_num at tie
  · norm_num at tie

theorem signed_scalar (s : Memory) :
    Runs (window 276 3 2 2) scoreText (entry s) 82 scoreWrites (fun y => y 220 = 145) := by
  have h := input s
  have lay : Layout (window 276 3 2 2) 258 262 264 2 2 := layout.select 0
  have args : ScoreInput 258 262 264 matrix target (candidates 0) (entry s) :=
    ⟨h.args.toArgs, h.xs, h.vs, h.zs 0⟩
  obtain ⟨_, path, res⟩ := score_exact lay args fit.1 fit.2.1 (fit.2.2 0)
    (Nat.le_of_succ_le (window_fits ..))
  apply path.runs
  exact res.value.trans (congrFun results 0)

theorem signed_table (s : Memory) :
    Runs (window 276 3 2 2) tableText (entry s) 355 (tableWrites 272 4) (fun y =>
      y 272 = 145 ∧ y 273 = 5 ∧ y 274 = 5 ∧ y 275 = 5 ∧ y 28 = 272 ∧ y 31 = 276 ∧
      y 30 = 0 ∧ y 220 = 5) := by
  obtain ⟨_, path, res⟩ := table_exact layout (input s) fit.1 fit.2.1 fit.2.2
    (Nat.le_of_succ_le (window_fits ..))
  have vals := res.values
  have last := res.last 3 (by decide)
  rw [results] at vals last
  exact path.runs ⟨vals 0, vals 1, vals 2, vals 3, res.endpoints.ptr, res.endpoints.dest,
    res.endpoints.count, last⟩

theorem signed_select (s : Memory) :
    Runs (window 276 3 2 2) selectText (entry s) 395 (selectWrites 272 4) (fun y =>
      y 272 = 145 ∧ y 273 = 5 ∧ y 274 = 5 ∧ y 275 = 5 ∧ y 28 = 272 ∧ y 31 = 276 ∧
      y 33 = 1 ∧ y 220 = 5 ∧ y 257 = s 257 ∧ y 276 = s 276) := by
  obtain ⟨a, path, res⟩ := select_exact (by decide : 0 < 4) layout (input s)
    fit.1 fit.2.1 fit.2.2 (window_fits ..)
  obtain ⟨i, win, idx, val⟩ := res.winner
  have vals := res.values
  rw [first win] at idx val
  rw [results] at vals val
  apply path.runs
  refine ⟨vals 0, vals 1, vals 2, vals 3, res.endpoints.ptr, res.endpoints.dest, idx, val, ?_, ?_⟩
  · rw [path.frame 257 (by rw [mem_selectWrites]; omega)]
    simp [entry, data, Finsupp.update_apply]
  · rw [path.frame 276 (by rw [mem_selectWrites]; omega)]
    simp [entry, data, Finsupp.update_apply]

#print axioms signed_scalar
#print axioms signed_table
#print axioms signed_select

end Test

end CVPRelease.ScoreRAM
