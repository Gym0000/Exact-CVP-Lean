import ExactCVP.ReleaseClipRAMTest
import ExactCVP.ReleaseClipRAMReads

/-! # A mixed table with repeated rows, and a counter larger than the address range -/

namespace CVPRelease.ClipRAM

open LinftySVP.Algorithm (bits addressBits Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun)

namespace Test

def rows : IntTable 3 2 := ![coeff 9 2, coeff 9 3, coeff 9 2]

noncomputable def batchEntry (s : Memory) : Memory :=
  let data := (((entry s 9 2).update 263 (-9)).update 264 12)
  let more := (data.update 265 (-9)).update 266 11
  ((more.update 215 3).update 216 261).update 218 0

theorem batch_layout : BatchLayout (batchWindow 267 4 1 2 0 3) 258 260 261 1 2 3 :=
  ⟨by decide, by decide, by decide, by decide, by decide, le_rfl,
    apart_disjoint (.inl (by decide)), apart_disjoint (.inl (by decide)),
    apart_disjoint (.inl (by decide))⟩

theorem batch_input (s : Memory) : BatchInput 258 260 261 0 12 X rows (batchEntry s) := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩, ?_⟩
  all_goals try (intro i j; fin_cases i <;> fin_cases j)
  all_goals norm_num [batchEntry, entry, Finsupp.update_apply, rows, coeff, X]

theorem decisions : Moves.inside half 0 (rows 0) = true ∧
    Moves.inside half 0 (rows 1) = false ∧ Moves.inside half 0 (rows 2) = true := by
  change Moves.inside half 0 (coeff 9 2) = true ∧ Moves.inside half 0 (coeff 9 3) = false ∧
    Moves.inside half 0 (coeff 9 2) = true
  rw [Bool.eq_false_iff, ne_eq, ← scaled.le_iff, ← scaled.le_iff, cancellation, cancellation]
  decide

theorem mixed_ticks : batchTicks half rows 0 = 208 := by
  simp only [batchTicks, loopTicks, dite_eq_left (by decide : 2 < 3),
    dite_eq_left (by decide : 1 < 3), dite_eq_left (by decide : 0 < 3)]
  change setupTicks 1 0 + (2 + (1 + (3 + applyTicks 1 2 (Moves.inside half 0 (rows 2))) +
    2 + (1 + (3 + applyTicks 1 2 (Moves.inside half 0 (rows 1))) + 2 +
    (1 + (3 + applyTicks 1 2 (Moves.inside half 0 (rows 0))) + 2 + 3)))) = _
  rw [decisions.1, decisions.2.1, decisions.2.2]
  decide

/-- u = 0. Both identical boundary rows survive. Only the middle row is rejected. -/
theorem mixed (s : Memory) :
    Runs (batchWindow 267 4 1 2 0 3) batchText (batchEntry s) 208 (batchWrites 260 261 1 2 3)
      (fun y => y 261 = -9 ∧ y 262 = 11 ∧ y 263 = 0 ∧ y 264 = 0 ∧
        y 265 = -9 ∧ y 266 = 11 ∧ y 221 = 144 ∧ y 267 = s 267) ∧
    ∃ log, Edge.Observed batchText (batchEntry s) log ∧ reads log = 15 := by
  have fitRows : FitsTable 4 rows := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  obtain ⟨a, path, out⟩ := batch_exact batch_layout (batch_input s) scaled (bounds 0).1
    fitRows (bounds 0).2 (by decide)
  rw [mixed_ticks] at path
  have first := out.data 0
  have mid := out.data 1
  have last := out.data 2
  dsimp only at first mid last
  rw [Moves.clip, ite_eq_left decisions.1] at first
  rw [Moves.clip, decisions.2.1, ite_eq_right (by decide)] at mid
  rw [Moves.clip, ite_eq_left decisions.2.2] at last
  refine ⟨path.runs ⟨first 0, first 1, mid 0, mid 1, last 0, last 1,
    out.init.limit.trans (by decide), ?_⟩, _, path.accesses, batch_reads ..⟩
  rw [path.frame 267 (by decide)]
  simp [batchEntry, entry, Finsupp.update_apply]

theorem long_exponent (s : Memory) :
    Runs (window 263 4 1 2 4096) clipText ((entry s 1 5).update 218 4096) 20550
      (writes 260 261 1 2) (fun y =>
        y 221 = threshold 12 4096 ∧ y 261 = -1 ∧ y 262 = 6 ∧ y 220 = 900) := by
  have h : Input 258 260 261 4096 12 X (coeff 1 5) ((entry s 1 5).update 218 4096) := by
    refine ⟨⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩, ?_, ?_⟩
    all_goals try first
      | (intro i j; fin_cases i; fin_cases j)
      | (intro i; fin_cases i)
    all_goals norm_num [entry, Finsupp.update_apply, X, coeff]
  have lay : Layout (window 263 4 1 2 4096) 258 260 261 1 2 :=
    ⟨⟨by decide, by decide, by decide, by decide, by decide, le_rfl⟩,
      (layout 4).xq, (layout 4).xr, (layout 4).qr⟩
  have yes : Moves.inside half 4096 (coeff 1 5) = true := by
    rw [← scaled.le_iff, cancellation, threshold]
    have le : (2:ℤ)^2 ≤ 2^4096 := pow_le_pow_right₀ (by decide) (by decide)
    exact pow_le_pow_left₀ (by decide) (by omega) 2
  have fitRow : Fits 4 (coeff 1 5) := by intro i; fin_cases i <;> decide
  obtain ⟨_, path, out⟩ := clip_exact lay h scaled (bounds 0).1 fitRow (bounds 0).2 (window_wide ..)
  rw [yes] at path
  have row := out.output
  rw [Moves.clip, ite_eq_left yes] at row
  exact path.runs ⟨out.init.limit, row 0, row 1, out.score.trans ((cancellation ..).trans (by decide))⟩

end Test

#print axioms Test.mixed
#print axioms Test.batch_layout
#print axioms Test.mixed_ticks
#print axioms Test.batch_input
#print axioms Test.decisions
#print axioms Test.long_exponent

end CVPRelease.ClipRAM
