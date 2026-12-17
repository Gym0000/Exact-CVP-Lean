import ExactCVP.ReleaseFlagStep
import ExactCVP.ReleasePivot
import ExactCVP.ReleaseSVPBoost
import ExactCVP.ReleaseProjectionBits

/-!
# Greedy pivots preserve a single Gram–Schmidt bound

The comparison is made in the projected query, while the block change
acts on the unprojected columns. These two interfaces use different
definitions of the embedding of an integer matrix in a suffix.
-/

namespace CVPRelease.FlagBound

open Spec CVPBase CVPBase.Distance
open FlagStep (Changes run queryAt)
open Projector (squares)

variable {m n : ℕ} {A : Basis m n} {cs : Changes n}

/-- The two embeddings agree even for a singular suffix change. -/
theorem block_eq_embed (i : Fin n) (C : Tiny.Change (n - i.val)) :
    FlagStep.block i C = Pivot.embed n i.val C := by
  ext r j
  rcases lt_or_ge j.val i.val with hj | hj
  · rw [Pivot.embed_prefix C r j hj]
    change (FlagStep.block i C).col j r = _
    rw [FlagStep.block_prefix i C j hj]
    simp only [Pi.single_apply, Matrix.one_apply]
  · let b : Fin (n - i.val) := ⟨j.val - i.val, Nat.sub_lt_sub_right hj j.isLt⟩
    have he : Pick.offset i.val b = j := Fin.ext (Nat.add_sub_of_le hj)
    rw [← he, Pivot.embed_suffix]
    change (FlagStep.block i C).col (Pick.offset i.val b) r = _
    rw [FlagStep.block_suffix]
    rfl

/-- The actual first phase of a flag step is the rational pivot update. -/
theorem update_eq (A : Basis m n) (i : Fin n) (z : Coeff (n - i.val)) :
    FlagStep.update A i (Pivot.pivot z) = Pivot.update A i.val z := by
  rw [FlagStep.update, block_eq_embed]
  rfl

/-- Only the comparison with the first projected column is required.
The tuple need not be primitive or optimal. -/
def Accepted (A : Basis m n) (cs : Changes n) : Prop :=
  ∀ i : Fin n, ∃ z : Coeff (n - i.val), cs i = Pivot.pivot z ∧ z ≠ 0 ∧
    squared (queryAt A cs i) 0 z ≤ squares (run A cs i.val).basis i

theorem Accepted.det (h : Accepted A cs) (i : Fin n) : |(cs i).det| = 1 := by
  obtain ⟨z, eq, _⟩ := h i
  rw [eq]
  exact Int.isUnit_iff_abs_eq.mp (Pivot.pivot_unit z)

theorem Accepted.represents (h : Accepted A cs) (hA : LinearIndependent ℚ A.col) (k : ℕ) :
    (run A cs k).Represents A :=
  FlagStep.run_represents hA fun j _ => h.det j

theorem Accepted.legal (h : Accepted A cs) (hA : LinearIndependent ℚ A.col) (i : Fin n) :
    0 < n - i.val ∧ LinearIndependent ℚ (queryAt A cs i).col :=
  FlagStep.queryAt_legal hA fun j _ => h.det j

/-- Actual greedy outputs on arbitrary tapes supply the comparison.
The completions already give independence before applying the selector theorem. -/
theorem accepted_of_greedy (hA : LinearIndependent ℚ A.col)
    (hc : ∀ i : Fin n, ∃ (tie : SVPBoost.Tie (n - i.val)) (xs : SVPBoost.Tape (n - i.val)),
      cs i = Pivot.pivot (SVPBoost.greedy (run A cs i.val).basis i tie xs)) :
    Accepted A cs := by
  have det (i : Fin n) : |(cs i).det| = 1 := by
    obtain ⟨tie, xs, eq⟩ := hc i
    rw [eq]
    exact Int.isUnit_iff_abs_eq.mp (Pivot.pivot_unit _)
  intro i
  obtain ⟨tie, xs, eq⟩ := hc i
  have hi : LinearIndependent ℚ (run A cs i.val).basis.col :=
    (FlagStep.run_represents hA fun j _ => det j).independent
  obtain ⟨safe, le⟩ := SVPBoost.greedy_safe _ i hi tie xs
  exact ⟨_, eq, safe.ne, le⟩

/-- A full pivot and descending pass preserve any common squared bound. -/
theorem step_squares_le (i : Fin n) (z : Coeff (n - i.val)) {q : ℚ}
    (short : squared (Projector.image A i.val) 0 z ≤ squares A i)
    (old : ∀ j, squares A j ≤ q) :
    ∀ j, squares (FlagStep.step A i (Pivot.pivot z)).basis j ≤ q := by
  rw [FlagStep.step_squares, update_eq]
  exact Pivot.squares_bound A i.val z (short.trans (old i)) old

/-- No growth, including steps after the last column. This invariant
does not require linear independence or any bit hypothesis. -/
theorem Accepted.squares_le (h : Accepted A cs) {q : ℚ} (old : ∀ j, squares A j ≤ q)
    (k : ℕ) : ∀ j, squares (run A cs k).basis j ≤ q := by
  induction k with
  | zero =>
    rw [FlagStep.run_zero]
    exact old
  | succ k ih =>
    by_cases hk : k < n
    · let i : Fin n := ⟨k, hk⟩
      obtain ⟨z, eq, _, short⟩ := h i
      rw [FlagStep.run_basis A cs i, eq]
      exact step_squares_le i z short ih
    · rw [run, dite_eq_right hk]
      exact ih

/-- The initial basis need not be size reduced. Every positive stage is,
including saturated runs and the empty rank. -/
theorem run_sizeReduced (A : Basis m n) (cs : Changes n) {k : ℕ} (hk : 0 < k) :
    IsSizeReduced (run A cs k).basis := by
  rcases k with _ | k
  · exact (Nat.lt_irrefl _ hk).elim
  by_cases h : k < n
  · let i : Fin n := ⟨k, h⟩
    rw [FlagStep.run_basis A cs i]
    exact FlagStep.step_sizeReduced _ _ _
  · rw [FlagStep.run_saturated A cs (by omega)]
    exact FlagStep.run_sizeReduced A cs

end CVPRelease.FlagBound
