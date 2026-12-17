import ExactCVP.ReleaseSVPBoostHistory

/-!
# Greedy choices on projected columns

Each proper prefix cut gives a positive-rank query in the original row
space. The comparison with the first column is exactly the comparison with
the corresponding Gram–Schmidt length. A factor-two check uses that same
rational score and supplies a concrete violating tuple on rejection.
-/

namespace CVPRelease.SVPBoost

open Spec (Basis Coeff Shortest)
open RationalChart
open Scalar.Fraction (encode)
open CVPBase.Distance (squared)
open LinftySVP.Algorithm (Program)
open scoped ENNReal

variable {m n : ℕ} (A : Basis m n) (i : Fin n)

theorem remaining {a b : ℕ} (h : a < b) : 0 < b - a := by
  induction a generalizing b with
  | zero => exact h
  | succ a ih =>
    cases b with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ b => rw [Nat.succ_sub_succ]; exact ih (Nat.lt_of_succ_lt_succ h)

def projected (rule : Tape (n-i.val) → Tie (n-i.val)) : Query :=
  ⟨m, n-i.val, Projector.image A i.val, remaining i.isLt, rule⟩

theorem projected_full (hA : LinearIndependent ℚ A.col)
    (rule : Tape (n-i.val) → Tie (n-i.val)) :
    LinearIndependent ℚ (projected A i rule).matrix.col :=
  Projector.image_independent A hA i.val

theorem point_unit (j : Fin n) : Exact.point A (unit j) = A.col j := by
  have eq : (fun k => (unit j k : ℚ)) = (Pi.single j 1 : Fin n → ℚ) := by
    rw [unit_eq]
    funext k
    by_cases h : k = j
    · simp [h]
    · simp [Pi.single_eq_of_ne h]
  rw [Exact.point_eq, eq, Matrix.mulVec_single_one]

theorem projected_first :
    squared (Projector.image A i.val) 0 (unit ⟨0, remaining i.isLt⟩) =
      Projector.squares A i := by
  rw [← score_eq, score, point_unit, Projector.col_image, projectOff_eq, Projector.squares,
    Exact.gs_eq, CVPBase.rationalGS_eq_projectAway]
  rfl

/-- Select integer coordinates in the suffix. -/
def greedy (tie : Tie (n-i.val)) (xs : Tape (n-i.val)) : Coeff (n-i.val) :=
  select (Projector.image A i.val) (remaining i.isLt) tie xs

theorem greedy_safe (hA : LinearIndependent ℚ A.col) (tie : Tie (n-i.val))
    (xs : Tape (n-i.val)) :
    Safe (Projector.image A i.val) (remaining i.isLt) (greedy A i tie xs) ∧
    squared (Projector.image A i.val) 0 (greedy A i tie xs) ≤ Projector.squares A i := by
  have safe := select_safe _ (remaining i.isLt) tie
    (Projector.image_independent A hA i.val) xs
  refine ⟨safe, ?_⟩
  rw [← projected_first, unit_eq]
  exact safe.first

theorem greedy_projected (tie : Tie (n-i.val)) (xs : Tape (n-i.val)) :
    Exact.point (Projector.image A i.val) (greedy A i tie xs) =
      projectOff A i.val (suffixLift A i.val (greedy A i tie xs)) :=
  Projector.point_image A i.val _

/-- The test is a comparison against a supplied nonzero competitor.
It never attempts to recognize a globally shortest vector. -/
def checkColumn (z : Coeff (n-i.val)) : Bool :=
  (encode (Projector.squares A i)).le
    (encode (Exact.mul (Exact.integer 4) (score (Projector.image A i.val) z)))

def ColumnBound : Prop :=
  ∀ z : Coeff (n-i.val), z ≠ 0 →
    Projector.squares A i ≤ 4 * squared (Projector.image A i.val) 0 z

theorem checkColumn_eq (z : Coeff (n-i.val)) :
    checkColumn A i z = true ↔
      Projector.squares A i ≤ 4 * squared (Projector.image A i.val) 0 z := by
  simp only [checkColumn, Scalar.Fraction.le_eq, decide_eq_true_eq, Exact.mul_eq,
    Exact.integer_eq, score_eq, Int.cast_ofNat]

theorem checkColumn_iff {z : Coeff (n-i.val)}
    (h : Shortest (Projector.image A i.val) z) :
    checkColumn A i z = true ↔ ColumnBound A i := by
  rw [checkColumn_eq]
  exact ⟨fun le b hb => le.trans (mul_le_mul_of_nonneg_left (h.2 b hb) (by norm_num)),
    fun valid => valid z h.1⟩

theorem reject_witness (tie : Tie (n-i.val)) (xs : Tape (n-i.val))
    (no : checkColumn A i (greedy A i tie xs) = false) :
    greedy A i tie xs ≠ 0 ∧
      4 * squared (Projector.image A i.val) 0 (greedy A i tie xs) < Projector.squares A i := by
  refine ⟨(select_spec _ _ _ _).ne, lt_of_not_ge ?_⟩
  rw [← checkColumn_eq, no]
  decide

theorem projected_error {S : Program} {T : ℕ} (hA : LinearIndependent ℚ A.col)
    (sol : Trial S (Projector.image A i.val) T) (k : ℕ) (tie : Tie (n-i.val)) :
    (tapes S (Projector.image A i.val) T k).toOuterMeasure
      {xs | ¬ Shortest (Projector.image A i.val) (greedy A i tie xs) ∨
        ¬ (checkColumn A i (greedy A i tie xs) = true ↔ ColumnBound A i)} ≤ error k := by
  have h := Projector.image_independent A hA i.val
  refine le_trans ((tapes S _ T k).toOuterMeasure.mono ?_)
    (tape_error (remaining i.isLt) h sol k (fun _ => tie))
  rintro xs bad best
  exact bad.elim (fun no => no best) (fun no => no (checkColumn_iff A i best))

/-- Branch on the observed tape and its greedy winner at an actual cut.
The continuation may replace the entire matrix for its next query. -/
def askProjected {α : Type} {u : ℕ} (rank : Ranked (Projector.image A i.val))
    (rule : Tape (n-i.val) → Tie (n-i.val))
    (next : Tape (n-i.val) → Coeff (n-i.val) → Plan α u) : Plan α (u+1) :=
  .ask (projected A i rule) rank next

#print axioms remaining
#print axioms Projector.image
#print axioms projected
#print axioms greedy
#print axioms askProjected
#print axioms checkColumn
#print axioms projected_full
#print axioms point_unit
#print axioms greedy_projected
#print axioms checkColumn_eq
#print axioms checkColumn_iff
#print axioms reject_witness
#print axioms projected_first
#print axioms greedy_safe
#print axioms projected_error

end CVPRelease.SVPBoost
