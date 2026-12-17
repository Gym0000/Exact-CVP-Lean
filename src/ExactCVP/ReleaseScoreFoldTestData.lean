import ExactCVP.ReleaseScoreFoldBoundary

/-!
# Signed rational fixture

The basis is [1/2] and the target is [-1]. The cleared inputs are 1
and -2. Four present entries have keys 25, 9, 9, 9. A zero coefficient
would have key 4. The last descriptor ends at the exclusive window limit.
All missing address words and all working registers remain arbitrary.
-/

namespace CVPRelease.ScoreFold

open LinftySVP.Algorithm (Memory Program State bits run)
open LinftySVP.Algorithm.Structured (At fragment SameOutside testState testState_pc Op
  transfer transfer_mem transfer_pc run_transfer)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log rowView)
open ScoreRAM
open Spec (Basis Coeff)
open CVPBase.Distance (key squared denominator)

namespace Test

noncomputable def basis : Basis 1 1 := Matrix.of fun _ _ => 1/2
noncomputable def target : Fin 1 → ℚ := fun _ => -1
def vec (b : ℤ) : Coeff 1 := fun _ => b
def row (r : ℕ) (b : ℤ) : Row 1 := (r, vec b)
def far := row 260 3
def first := row 261 (-5)
def tied := row 262 1
def repeatRow := row 263 (-5)
def events : List (Reply 1) :=
  [none, none, some far, none, some first, some tied, some repeatRow, none]

abbrev win := window 282 3 1 1

theorem cleared : clearedX basis target 0 0 = 1 ∧ clearedV basis target 0 = -2 := by
  norm_num [clearedX, clearedV, denominator, CVPBase.Distance.clear, basis, target]

theorem key_vec (b : ℤ) : key basis target (vec b) = (b+2)^2 := by
  change score (clearedX basis target) (clearedV basis target) (vec b) = _
  simp [score, square, dot, cleared.1, cleared.2, vec]

theorem improve : Tiny.score basis target first.2 < Tiny.score basis target far.2 := by
  apply (score_lt_iff basis target _ _).mp
  rw [score_key, score_key]
  norm_num [first, far, row, key_vec]

theorem tie : Tiny.score basis target tied.2 = Tiny.score basis target first.2 := by
  apply (score_eq_iff basis target _ _).mp
  rw [score_key, score_key]
  norm_num [first, tied, row, key_vec]

theorem zero_better : Tiny.score basis target (vec 0) < Tiny.score basis target first.2 := by
  apply (score_lt_iff basis target _ _).mp
  rw [score_key, score_key]
  norm_num [first, row, key_vec]

theorem chosen : bestRow basis target events = some first := by
  simp only [events, bestRow, List.foldl_cons, List.foldl_nil, advance, ite_eq_left improve,
    tie, lt_self_iff_false, ite_false]
  change (if Tiny.score basis target first.2 < Tiny.score basis target first.2
    then some repeatRow else some first) = some first
  rw [ite_eq_right (lt_irrefl _)]

noncomputable def data (s : Memory) : Memory :=
  let u := ((s.update 258 1).update 259 (-2)).update 260 3
  (((u.update 261 (-5)).update 262 1).update 263 (-5)).update 264 0

noncomputable def descriptors (s : Memory) : Memory :=
  let u := (((data s).update 266 0).update 268 0).update 270 1
  let v := ((u.update 271 260).update 272 0).update 274 1
  let z := ((v.update 275 261).update 276 1).update 277 262
  ((z.update 278 1).update 279 263).update 280 0

/-- The stream and each pair test share the same descriptor area. -/
noncomputable def entry (s : Memory) (d : ℕ) : Memory :=
  let u := (((descriptors s).update 210 1).update 211 1).update 212 258
  (((u.update 213 259).update 221 8).update 222 (d : ℤ)).update 223 264

theorem inputs (s : Memory) (d : ℕ) : Inputs win 258 259 3 basis target (entry s d) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [entry, Finsupp.update_apply]
  · simp [entry, Finsupp.update_apply]
  · simp [entry, Finsupp.update_apply]
  · simp [entry, Finsupp.update_apply]
  · intro i j
    fin_cases i; fin_cases j
    simpa [entry, descriptors, data, Finsupp.update_apply] using cleared.1.symm
  · intro i
    fin_cases i
    simpa [entry, descriptors, data, Finsupp.update_apply] using cleared.2.symm
  · intro i j
    fin_cases i; fin_cases j
    change bits (clearedX basis target 0 0) ≤ 3
    rw [cleared.1]
    decide
  · intro i
    fin_cases i
    change bits (clearedV basis target 0) ≤ 3
    rw [cleared.2]
    decide

theorem base (s : Memory) (d : ℕ) : entry s d 222 = (d : ℤ) := by
  simp [entry, Finsupp.update_apply]

theorem zeroRow (s : Memory) (d : ℕ) : ZeroRow win 1 (entry s d) := by
  refine ⟨264, by simp [entry], by decide, by decide, ?_⟩
  intro i
  fin_cases i
  simp [entry, descriptors, data, Finsupp.update_apply]

theorem someSlot {s : Memory} {d r : ℕ} {b : ℤ} (tag : s d = 1) (ptr : s (d+1) = (r : ℤ))
    (high : 258 ≤ r) (endRow : r+1 ≤ 282) (data : s r = b) (fit : bits b ≤ 3) :
    Slot win 3 s d (some (row r b)) := by
  refine ⟨tag, ?_⟩
  intro x eq
  cases eq
  refine ⟨ptr, ⟨high, endRow, ?_⟩, fun _ => fit⟩
  intro i
  fin_cases i
  exact data

theorem noneSlot {s : Memory} {d : ℕ} (tag : s d = 0) : Slot win 3 s d (none : Reply 1) :=
  ⟨tag, fun _ e => nomatch e⟩

theorem slots (s : Memory) (d : ℕ) : StreamAt win 3 (entry s d) 266 events := by
  refine ⟨by decide, by decide, noneSlot ?_, noneSlot ?_, someSlot ?_ ?_ (by decide) (by decide)
    ?_ (by decide), noneSlot ?_, someSlot ?_ ?_ (by decide) (by decide) ?_ (by decide),
    someSlot ?_ ?_ (by decide) (by decide) ?_ (by decide),
    someSlot ?_ ?_ (by decide) (by decide) ?_ (by decide), noneSlot ?_, trivial⟩
  all_goals norm_num [entry, descriptors, data, Finsupp.update_apply]

#print axioms cleared
#print axioms improve
#print axioms tie
#print axioms base
#print axioms zeroRow
#print axioms someSlot
#print axioms noneSlot
#print axioms key_vec
#print axioms chosen
#print axioms inputs
#print axioms slots

end Test
end CVPRelease.ScoreFold
