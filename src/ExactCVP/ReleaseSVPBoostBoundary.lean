import ExactCVP.ReleaseSVPBoostCheck
import ExactCVP.ReleaseSVPBoostCustomer
import ExactCVP.ReleaseSVPBoostWidths

/-!
# Kernel-checked boundaries

The three-by-two fixture has columns (4,0,0) and (4,1/2,0).
Their difference is shortest. The best single column is much longer.
-/

namespace CVPRelease.SVPBoost.Boundary

open Spec (Basis Coeff Shortest)
open RationalChart
open CVPBase.Distance (squared)
open LinftySVP.Algorithm (Program)
open scoped ENNReal

def matrix : Basis 3 2 := fun r j =>
  if r.val = 0 then Exact.integer 4
  else if r.val = 1 ∧ j.val = 1 then Exact.div (Exact.integer 1) (Exact.integer 2)
  else Exact.zero

def diff : Coeff 2 := fun j => if j.val = 0 then -1 else 1

def other : Coeff 2 := fun j => if j.val = 0 then 1 else -1

def keep : Tie 2 := fun _ _ => false

def replace : Tie 2 := fun _ _ => true

theorem independent : LinearIndependent ℚ matrix.col := by
  apply (ranked_iff matrix).mp
  intro i
  fin_cases i <;> decide

theorem distance (z : Coeff 2) :
    squared matrix 0 z = (4 * ((z 0 : ℚ) + z 1)) ^ 2 + ((z 1 : ℚ) / 2) ^ 2 := by
  norm_num [squared, Fin.sum_univ_three, Fin.sum_univ_two, matrix, Exact.integer_eq,
    Exact.div_eq, Exact.zero_eq]
  ring

theorem diff_shortest : Shortest matrix diff := by
  have val : squared matrix 0 diff = 1/4 := by rw [distance]; norm_num [diff]
  refine ⟨fun h => absurd (congrFun h 0) (by decide), ?_⟩
  intro z nz
  rw [val, distance]
  by_cases zero : z 1 = 0
  · have ne : z 0 ≠ 0 := by
      intro h
      apply nz
      funext i
      fin_cases i
      · exact h
      · exact zero
    have le : (1 : ℚ) ≤ (z 0 : ℚ)^2 := by exact_mod_cast (sq_pos_of_ne_zero ne : 0 < (z 0)^2)
    rw [zero]
    push_cast
    nlinarith
  · have le : (1 : ℚ) ≤ (z 1 : ℚ)^2 := by exact_mod_cast (sq_pos_of_ne_zero zero : 0 < (z 1)^2)
    nlinarith [sq_nonneg (4 * ((z 0 : ℚ) + z 1))]

theorem empty_fallback :
    List.ofFn (select matrix (by decide) keep []) = [1, 0] ∧
    score matrix (fallback matrix (by decide) keep) = 16 := by decide

theorem all_failed :
    List.ofFn (select matrix (by decide) keep
      [none, some (fun _ => 0), some (fun _ => -37), none]) = [1, 0] := by decide +kernel

theorem true_ties :
    let xs : Tape 2 := [none, some diff, some other, some (fun _ => 0), none]
    List.ofFn (select matrix (by decide) keep xs) = [-1, 1] ∧
    List.ofFn (select matrix (by decide) replace xs) = [1, -1] ∧
    score matrix diff = score matrix other := by decide +kernel

/-- Missing and zero leave the incumbent alone, even with tempting dirt
in both cells. A genuine short vector beats the fallback. -/
theorem flags_and_words :
    let dirty := fun a : ℕ => if a = 1000 then (-1 : ℤ) else if a = 1001 then 1 else 0
    let zero := fun a : ℕ => if a = 2 then (1 : ℤ) else 0
    let ok := fun a : ℕ => if a = 2 then (1 : ℤ) else dirty a
    List.ofFn (chooseWords matrix (by decide) (fun _ => keep) 1000 [dirty, zero]) = [1, 0] ∧
    List.ofFn (chooseWords matrix (by decide) (fun _ => keep) 1000 [ok, dirty, zero]) = [-1, 1] :=
  by decide

/-- The first cut witnesses failure of reduction. The remaining one-column
projection has squared length one quarter and passes even on an empty tape. -/
theorem cuts :
    test matrix 0 keep [some diff] = false ∧
    test matrix 0 keep [none] = true ∧
    test matrix 1 (fun _ _ => false) [] = true ∧
    score (Projector.image matrix 1) (greedy matrix 1 (fun _ _ => false) []) = ⟨1, 4, by decide, by decide⟩ := by
  decide +kernel

theorem fallback_not_shortest : ¬ Shortest matrix (fallback matrix (by decide) keep) := by
  intro h
  have le := h.2 diff diff_shortest.1
  rw [← score_eq, ← score_eq, empty_fallback.2] at le
  exact (by decide : ¬ (16 : ℚ) ≤ score matrix diff) le

/-- Zero repetitions have mass one on the empty tape and may fail with certainty. -/
theorem zero_repetitions (S : Program) (T : ℕ) :
    (output S matrix T 0 (by decide) keep).toOuterMeasure {z | ¬ Shortest matrix z} = 1 ∧
    (tapes S matrix T 0).toOuterMeasure {xs | Hit matrix xs} = 0 := by
  rw [output_error_exact, dite_eq_right fallback_not_shortest, pow_zero, tapes_zero]
  simp [Hit]

theorem no_queries {α : Type} (a : α) (S : Program) (τ : CVP.Parameters.Cost) (k u : ℕ) :
    ((Plan.done (u := u) a).run S τ k).toOuterMeasure (Fails Record.hit) = 0 := by
  simp [Plan.run, Fails, All]

/-- The second column wins without any replies. Squared length four
against four times one is exactly the accepting threshold. -/
def diagonal : Basis 2 2 := fun i j =>
  if i.val = j.val then Exact.integer (if j.val = 0 then 2 else 1) else Exact.zero

theorem threshold :
    List.ofFn (select diagonal (by decide) keep [none]) = [0, 1] ∧
    Projector.squares diagonal 0 = 4 ∧
    score diagonal (fallback diagonal (by decide) keep) = 1 ∧
    test diagonal 0 keep [] = true := by decide +kernel

/-- A zero matrix of positive rank cannot be supplied as an honest query. -/
theorem singular : ¬ Ranked (fun _ _ => Exact.zero : Basis 3 2) := by
  intro h
  have bad := h 0
  exact (by decide : ¬ (Scalar.Fraction.encode
    (Projector.squares (fun _ _ => Exact.zero : Basis 3 2) 0)).le
      (Scalar.Fraction.encode Exact.zero) = false) bad

/-- With no columns the checker returns true without an SVP call. -/
theorem empty_check (m : ℕ) (A : Basis m 0) (cert : RankedCuts A) (rules : Rules 0)
    (S : Program) (τ : CVP.Parameters.Cost) (k : ℕ) :
    (checkPlan A cert rules).run S τ k = PMF.pure ([], true) := rfl

#print axioms matrix
#print axioms diagonal
#print axioms threshold
#print axioms singular
#print axioms empty_check
#print axioms diff
#print axioms other
#print axioms keep
#print axioms replace
#print axioms distance
#print axioms fallback_not_shortest
#print axioms independent
#print axioms diff_shortest
#print axioms empty_fallback
#print axioms all_failed
#print axioms true_ties
#print axioms flags_and_words
#print axioms cuts
#print axioms zero_repetitions
#print axioms no_queries

end CVPRelease.SVPBoost.Boundary
