import ExactCVP.ReleaseTiny
import ExactCVP.ReleaseLists
import ExactCVP.ReleaseTableRows
import ExactCVP.ReleaseSquareQuery

/-!
# Exact correction of an ordered root stream

The first entry of every move table leaves the current row unchanged. We
compare rational squared distances and use the winning *position* as the
stop test. A successful pass includes the test itself in the count.
-/

namespace CVPRelease.CleanList

open Spec CVP CVPBase.Distance

variable {p n : ℕ} (A : Basis p n) (t : Fin p → ℚ)

/-- The basis denominator is independent of the target. The extra pass
can confirm stationarity after the last permitted improvement. -/
def cap (d : ℕ) (q : ℚ) : ℕ :=
  3 + ScalarBounds.bits d + ScalarBounds.bits q.num.natAbs +
    2 * ScalarBounds.bits (SquareQuery.common A) + 1

theorem cap_eq (d : ℕ) (q : ℚ) : cap A d q = NetDepth.steps A d q + 1 := by
  simp only [cap, ScalarBounds.bits_eq_size, SquareQuery.common_eq, NetDepth.steps]

variable (us : List (Coeff n)) (c : Coeff n)

/-- Position zero is reserved even when the supplied list contains zeros. -/
def passIndex : ℕ :=
  Tiny.minIndex (0, Tiny.score A t c) 1 ((us.map (FixedMoves.move c)).map (Tiny.score A t))

theorem passIndex_eq : passIndex A t us c = FixedMoves.index A t us c := by
  rw [passIndex, Tiny.position_eq, Candidates.position, FixedMoves.index,
    FixedMoves.move_zero, List.map_map]
  rfl

/-- Read the original move at the winning position. -/
def advance : Coeff n :=
  FixedMoves.move c (Tiny.lookup (fun _ => 0) (passIndex A t us c) ((fun _ => 0) :: us))

theorem advance_eq : advance A t us c = FixedMoves.advance A t us c := by
  rw [advance, passIndex_eq, Tiny.lookup_eq]
  rfl

/-- Every equal-score earlier occurrence takes priority, including the
implicit zero. The strict descent assertion applies only to a nonzero index. -/
theorem pass_spec :
    (advance A t us c = c ↔ passIndex A t us c = 0) ∧
    (passIndex A t us c ≠ 0 → squared A t (advance A t us c) < squared A t c) ∧
    ∀ j u, (0 :: us)[j]? = some u →
      squared A t (advance A t us c) ≤ squared A t (FixedMoves.move c u) ∧
      (squared A t (advance A t us c) = squared A t (FixedMoves.move c u) →
        passIndex A t us c ≤ j) := by
  rw [advance_eq, passIndex_eq]
  have h := FixedMoves.chosen_spec A t us c
  exact ⟨h.unchanged, h.descent, h.best⟩

/-- Return the accepted row, if any, and the exact number of scans.
Running out of fuel discards the current row without testing it. -/
def correct : ℕ → Coeff n → Option (Coeff n) × ℕ
  | 0, _ => (none, 0)
  | k + 1, x =>
    let i := passIndex A t us x
    if i = 0 then (some x, 1)
    else
      let u := Tiny.lookup (fun _ => 0) i ((fun _ => 0) :: us)
      let r := correct k (FixedMoves.move x u)
      (r.1, r.2 + 1)

theorem correct_eq (fuel : ℕ) :
    correct A t us fuel c = FixedMoves.correct A t us fuel c := by
  induction fuel generalizing c with
  | zero => rfl
  | succ k ih =>
    rw [correct, FixedMoves.correct]
    change (if passIndex A t us c = 0 then (some c, 1)
      else ((correct A t us k (advance A t us c)).1,
            (correct A t us k (advance A t us c)).2 + 1)) = _
    rw [passIndex_eq, advance_eq, ih]

/-- The accepted row follows a strictly improving prefix and a first
stationary pass. Exhaustion means every scan improved the row. -/
theorem correct_spec (fuel : ℕ) :
    ∃ j ≤ fuel,
      (∀ i < j, squared A t (FixedMoves.walk A t us c (i+1)) <
        squared A t (FixedMoves.walk A t us c i)) ∧
      ((j = fuel ∧ correct A t us fuel c = (none, fuel)) ∨
       (j < fuel ∧ passIndex A t us (FixedMoves.walk A t us c j) = 0 ∧
        correct A t us fuel c = (some (FixedMoves.walk A t us c j), j + 1))) := by
  simp only [correct_eq, passIndex_eq, ← FixedMoves.stationary_iff]
  exact FixedMoves.correct_spec A t us c fuel

/-- A last improving step does not suffice to retain the record. -/
theorem correct_last (k : ℕ) :
    (correct A t us (k+1) c).1 =
      if passIndex A t us (FixedMoves.walk A t us c k) = 0
      then some (FixedMoves.walk A t us c k) else none := by
  rw [correct_eq, passIndex_eq, FixedMoves.correct_last]

/-- Correct independently in input order, preserving all accepted occurrences. -/
def survivors (xs : List (Coeff n)) (fuel : ℕ) : List (Coeff n) :=
  xs.filterMap fun x => (correct A t us fuel x).1

theorem survivors_eq (xs : List (Coeff n)) (fuel : ℕ) :
    survivors A t us xs fuel = NearTable.survivors A t us xs fuel := by
  simp only [survivors, correct_eq, NearTable.survivors]

#print axioms cap
#print axioms passIndex
#print axioms advance
#print axioms correct
#print axioms survivors
#print axioms cap_eq
#print axioms passIndex_eq
#print axioms advance_eq
#print axioms pass_spec
#print axioms correct_eq
#print axioms correct_spec
#print axioms correct_last
#print axioms survivors_eq

end CVPRelease.CleanList
