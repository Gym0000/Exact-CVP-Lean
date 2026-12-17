import ExactCVP.ReleaseFlagBoundPaths

/-!
# Boundary cases for the arithmetic bound

The rectangular example follows the selector through a complete pass
that fails factor-two HKZ. The diagonal example separates the weak
comparison from both shortestness and primitivity.
-/

namespace CVPRelease.FlagBound.Boundary

open Spec CVPBase CVPBase.Distance
open Spine (Fits)
open FlagStep (Changes run queryAt)
open SVPBoost.Boundary (matrix independent diff diff_shortest keep diagonal)

/-- The empty shape needs neither a positive field budget nor a query. -/
theorem empty {m : ℕ} (A : Basis m 0) (cs : Changes 0) (k : ℕ) :
    StageBounds A 0 k (run A cs k) ∧ run A cs k = LLLState.initial A ∧
    signedLength (run A cs k).change = 0 := by
  have h : Accepted A cs := fun i => Fin.elim0 i
  exact ⟨h.stage linearIndependent_empty_type (fun _ j => Fin.elim0 j) k,
    (FlagStep.run_empty A cs k).1, by simp [signedLength_eq]⟩

/-- Every guest either failed parsing or returned the zero tuple. -/
def misses : Choices 3 2 := fun _ _ => (fun _ _ => false, [none, some (fun _ => 0), none])

theorem matrix_fits : ∀ r j, Fits 3 (matrix r j) := by
  intro r j
  fin_cases r <;> fin_cases j <;> unfold Fits <;> decide

theorem first_miss :
    transcript matrix misses 0 = Pivot.pivot (SVPBoost.fallback matrix (by decide) keep) := by
  have sel : SVPBoost.greedy matrix 0 keep [none, some 0, none] =
      SVPBoost.fallback matrix (by decide) keep := by
    rw [SVPBoost.greedy]
    change SVPBoost.select (Projector.image matrix 0) (by decide) keep [none, some 0, none] = _
    rw [Projector.image_zero]
    exact SVPBoost.no_candidates _ _ _ _ (by simp)
  unfold transcript choose
  simp only [Fin.val_zero, follow, Tiny.start, misses]
  exact congrArg Pivot.pivot sel

/-- The accepted first word tuple is suboptimal. Its squared length
remains sixteen all the way through the last size reduction. -/
theorem missed_score :
    Projector.squares (run matrix (transcript matrix misses) 2).basis 0 = 16 := by
  let z := SVPBoost.fallback matrix (by decide) keep
  have gcd : Finset.univ.gcd z = 1 := by
    rw [← Completion.coeffGcd_eq]
    decide +kernel
  have col : (Pivot.pivot z).col (FlagStep.first (0 : Fin 2)) = z := by
    have eq := Pivot.gcd_smul_pivot_col z (by decide)
    rw [gcd, one_smul] at eq
    exact eq
  rw [FlagStep.run_squares, FlagStep.queryAt_zero, first_miss, col, ← SVPBoost.score_eq]
  exact SVPBoost.Boundary.empty_fallback.2

/-- A concrete failed path on a nonintegral 3 by 2 matrix. Its final
basis violates the HKZ condition by comparison with a point of score
one quarter. The same field bounds still hold, even after saturation. -/
theorem failed_pass :
    let cs := transcript matrix misses
    Accepted matrix cs ∧
    (∀ k, StageBounds matrix 3 k (run matrix cs k)) ∧
    (∀ i, QueryBounds matrix cs 3 i) ∧
    (run matrix cs 7).basis.den = 2 ∧
    ¬ Projector.Reduced (run matrix cs 2).basis := by
  intro cs
  have h : Accepted matrix cs := transcript_accepted independent misses
  refine ⟨h, h.stage independent matrix_fits, h.query independent matrix_fits, ?_, ?_⟩
  · rw [h.den_eq]
    apply Nat.dvd_antisymm
    · apply Matrix.den_dvd_iff.mpr
      intro r j
      fin_cases r <;> fin_cases j <;> decide
    · have he : (matrix 1 1).den = 2 := by decide
      exact he.symm.dvd.trans (Matrix.den_dvd_iff.mp (dvd_refl matrix.den) 1 1)
  · intro red
    obtain ⟨z, nz, eq⟩ := FlagStep.nonzero_representative
      (h.represents independent 2).same.symm diff_shortest.1
    have bad := red 0 z nz
    change Projector.squares (run matrix cs 2).basis 0 ≤
      4 * squared (Projector.image (run matrix cs 2).basis 0) 0 z at bad
    rw [Projector.image_zero, FlagStep.squared_eq_of_point_eq eq, missed_score,
      SVPBoost.Boundary.distance] at bad
    norm_num [diff] at bad

/-- The same budget covers a genuine shortest hit with a negative
coefficient, a rejected observation, and a decoded zero on the same tape. -/
theorem successful_selection :
    let z := SVPBoost.greedy matrix 0 keep [none, some diff, some 0]
    z = diff ∧ Shortest matrix z ∧ (answer z).length ≤ scale 3 2 3 ^ 9 ∧
      (∀ j, 2 * LinftySVP.Algorithm.bits (z j) + 2 ≤ scale 3 2 3 ^ 8) := by
  let xs : SVPBoost.Tape 2 := [none, some diff, some 0]
  have sel : SVPBoost.greedy matrix 0 keep xs =
      SVPBoost.select matrix (by decide) keep xs := by
    change SVPBoost.select (Projector.image matrix 0) (by decide) keep xs = _
    rw [Projector.image_zero]
  have best : Shortest matrix (SVPBoost.greedy matrix 0 keep xs) := by
    rw [sel]
    exact SVPBoost.select_hit _ _ _ (by simp [xs]) diff_shortest
  have winner : SVPBoost.greedy matrix 0 keep xs = diff := by
    rw [sel]
    apply List.ofFn_injective
    decide +kernel
  have budget := ((transcript_accepted independent misses).query independent
    matrix_fits 0).selected keep xs
  rw [show (run matrix (transcript matrix misses) (0 : Fin 2).val).basis = matrix from rfl] at budget
  exact ⟨winner, best, budget.2.2.2, budget.2.2.1⟩

/-- A nonprimitive candidate for the diagonal columns of lengths two and one. -/
def twice : Coeff 2 := fun j => if j.val = 0 then 0 else 2

/-- The future slot is deliberately singular. -/
def unfinished : Changes 2 := fun i =>
  if i.val = 0 then Pivot.pivot (fun j => if j.val = 0 then 0 else 2) else fun _ _ => 0

theorem diagonal_full : LinearIndependent ℚ diagonal.col := by
  apply (SVPBoost.ranked_iff _).mp
  intro i
  fin_cases i <;> decide

theorem diagonal_fits : ∀ r j, Fits 2 (diagonal r j) := by
  intro r j
  fin_cases r <;> fin_cases j <;> unfold Fits <;> decide

theorem equality_case :
    Completion.coeffGcd twice = 2 ∧
    squared diagonal 0 twice = Projector.squares diagonal 0 ∧
    ¬ Shortest diagonal twice ∧
    Projector.squares diagonal 0 < squared diagonal 0 (fun j => if j.val = 0 then 0 else 3) := by
  have score : squared diagonal 0 twice = 4 := by rw [← SVPBoost.score_eq]; decide
  have pivot : Projector.squares diagonal 0 = 4 := SVPBoost.Boundary.threshold.2.1
  refine ⟨by decide, score.trans pivot.symm, ?_, ?_⟩
  · intro best
    have le := best.2 _ (SVPBoost.unit_ne 1)
    rw [score, ← SVPBoost.score_eq] at le
    exact (by decide : ¬ (4 : ℚ) ≤ SVPBoost.score diagonal (SVPBoost.unit 1)) le
  · rw [pivot, ← SVPBoost.score_eq]
    decide

/-- Only the first accepted pivot is needed at the last rank-one query. -/
theorem singular_future :
    Through diagonal unfinished 1 ∧ ¬ Accepted diagonal unfinished ∧
    (queryAt diagonal unfinished 1).rank = 1 ∧
    (svpBits (queryAt diagonal unfinished 1)).length ≤ scale 2 2 2 ^ 8 ∧
    StageBounds diagonal 2 1 (run diagonal unfinished 1) := by
  have h : Through diagonal unfinished 1 := by
    intro i hi
    have e : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi))
    subst i
    refine ⟨twice, rfl, fun zero => absurd (congrFun zero 1) (by decide), ?_⟩
    rw [FlagStep.queryAt_zero]
    change squared diagonal 0 twice ≤ Projector.squares (run diagonal unfinished 0).basis 0
    rw [FlagStep.run_zero]
    exact equality_case.2.1.le
  have next := next_query diagonal_full diagonal_fits (1 : Fin 2) h
  refine ⟨h, ?_, ?_, next.2.2.1, h.stage diagonal_full diagonal_fits⟩
  · intro full
    have det := full.det 1
    change |(0 : Tiny.Change 1).det| = 1 at det
    simp at det
  · rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card next.1.2, Fintype.card_fin]
    rfl

#print axioms misses
#print axioms twice
#print axioms unfinished

end CVPRelease.FlagBound.Boundary
