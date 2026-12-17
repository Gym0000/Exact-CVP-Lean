import ExactCVP.ReleaseFlagStepRun

/-!
# Boundaries of a flag run

The current query is independent of all later choices. The empty input
executes no change, and the last legal query completes the criterion.
A singular suffix can genuinely invalidate independence.
-/

namespace CVPRelease.FlagStep

open Spec CVPBase CVPBase.Distance
open Projector (image squares)
open Tiny (Change)

variable {m n k : ℕ} {A : Basis m n} {cs ds : Changes n} {i : Fin n}

theorem run_congr (A : Basis m n) (h : ∀ j : Fin n, j.val < k → cs j = ds j) :
    run A cs k = run A ds k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e := ih fun j hj => h j (Nat.lt_succ_of_lt hj)
    by_cases hk : k < n
    · let j : Fin n := ⟨k, hk⟩
      rw [run_succ A cs j, run_succ A ds j, e, h j (Nat.lt_succ_self k)]
    · rw [run, dite_eq_right hk, run, dite_eq_right hk, e]

/-- In particular the completion being requested cannot affect its own query. -/
theorem queryAt_congr (A : Basis m n) (h : ∀ j : Fin n, j.val < i.val → cs j = ds j) :
    queryAt A cs i = queryAt A ds i := by
  rw [queryAt, queryAt, run_congr A h]

theorem run_saturated (A : Basis m n) (cs : Changes n) (hk : n ≤ k) :
    run A cs k = run A cs n := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [run, dite_eq_right (Nat.not_lt.mpr hk), ih]

theorem run_empty (A : Basis m 0) (cs : Changes 0) (k : ℕ) :
    run A cs k = LLLState.initial A ∧ Projector.Reduced (run A cs k).basis := by
  rw [run_saturated A cs (Nat.zero_le k), run_zero]
  exact ⟨rfl, fun j => Fin.elim0 j⟩

theorem queryAt_zero (A : Basis m (n + 1)) (cs : Changes (n + 1)) :
    queryAt A cs 0 = A := by
  change image (run A cs 0).basis 0 = A
  rw [run_zero, Projector.image_zero]
  rfl

theorem queryAt_last {A : Basis m (n + 1)} {cs : Changes (n + 1)}
    (hA : LinearIndependent ℚ A.col)
    (hc : ∀ j : Fin (n + 1), j.val < n → |(cs j).det| = 1) :
    (queryAt A cs (Fin.last n)).rank = 1 := by
  have hi := (run_represents hA hc).independent
  change (image (run A cs n).basis n).rank = 1
  rw [Projector.image_rank _ hi]
  omega

/-- At the last index, a single successful reply discharges the full criterion. -/
theorem last_step {A : Basis m (n + 1)} {C : Change (n + 1 - (Fin.last n).val)}
    (hs : Success A (Fin.last n) C) (h : Partial A n) :
    Projector.Reduced (step A (Fin.last n) C).basis :=
  (partial_full_iff _).mp (hs.step_advance h)

/-- An identity completion leaves the raw matrix unchanged. -/
theorem update_one (A : Basis m n) (i : Fin n) : update A i 1 = A := by
  apply Matrix.ext_col
  intro j
  rcases lt_or_ge j.val i.val with hj | hj
  · exact update_prefix A i 1 j hj
  · let b : Fin (n - i.val) := ⟨j.val - i.val, Nat.sub_lt_sub_right hj j.isLt⟩
    have eq : Pick.offset i.val b = j := Fin.ext (Nat.add_sub_of_le hj)
    have he := update_suffix A i 1
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at he
    rw [← eq]
    exact congrArg (fun M => Matrix.col M b) he

/-- A singular guest can erase the pivot. The post-pass equivalence for
`Partial` and equality of lengths are still valid on this path. -/
theorem step_zero_change (A : Basis m n) (i : Fin n) :
    squares (step A i 0).basis i = 0 ∧ ¬LinearIndependent ℚ (step A i 0).basis.col := by
  have hz : squares (step A i 0).basis i = 0 := by
    rw [step_squares, update_score, score_eq_dot,
      show (0 : Change (n - i.val)).col (first i) = 0 from rfl, map_zero, zero_dotProduct]
  exact ⟨hz, fun h => (Projector.squares_pos _ h i).ne' hz⟩

/-- At a positive cut a zero block also invalidates the first inequality
on independent input. A nonzero kernel tuple competes with a positive pivot. -/
theorem step_zero_not_partial (hA : LinearIndependent ℚ A.col) (hi : 0 < i.val) :
    ¬Partial (step A i 0).basis i.val := by
  let j : Fin n := ⟨0, hi.trans i.isLt⟩
  have hp : 0 < squares (step A i 0).basis j := by
    rw [step_squares, update_squares_before A i 0 j hi]
    exact Projector.squares_pos A hA j
  intro h
  apply (step_zero_change A i).2
  apply latticeMap_injective_iff.mp
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  by_contra hn
  have bad : squares (step A i 0).basis j ≤
      4 * squared (image (step A i 0).basis 0) 0 z := h j hi z hn
  rw [Projector.image_zero, score_eq_dot, hz, zero_dotProduct, mul_zero] at bad
  exact hp.not_ge bad

end CVPRelease.FlagStep
