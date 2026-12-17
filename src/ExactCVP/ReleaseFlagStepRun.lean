import ExactCVP.ReleaseFlagStepPass

/-!
# Iterating the rational update

A transcript supplies one square integer matrix of the right width at
each index. Its validity is checked mathematically against the successive
bases actually produced. This avoids requiring a solver on unrelated
inputs, a particular tie-breaking rule, or an initially reduced basis.
-/

namespace CVPRelease.FlagStep

open Spec CVPBase CVPBase.Distance RationalChart
open Projector (image squares)
open Tiny (Change push)

variable {m n : ℕ}

/-- A record of the guest completions in query order. -/
abbrev Changes (n : ℕ) := (i : Fin n) → Change (n - i.val)

/-- Perform one step and compose its coefficient map with the previous one. -/
def accumulate (s : LLLState m n) (i : Fin n) (C : Change (n - i.val)) : LLLState m n :=
  let t := step s.basis i C
  Tiny.cacheState ⟨t.basis, Tiny.compose s.change t.change, s.swaps⟩

/-- Replay the first `k` changes, stopping once all columns have been used. -/
def run (A : Basis m n) (cs : Changes n) : ℕ → LLLState m n
  | 0 => Tiny.start A
  | k+1 =>
    let s := run A cs k
    if h : k < n then accumulate s ⟨k, h⟩ (cs ⟨k, h⟩) else s

/-- The query at an index uses only the transcript strictly before it. -/
def queryAt (A : Basis m n) (cs : Changes n) (i : Fin n) : Basis m (n - i.val) :=
  image (run A cs i.val).basis i.val

variable (A : Basis m n) (cs : Changes n) (i : Fin n)

theorem run_zero : run A cs 0 = LLLState.initial A := Tiny.start_eq A

theorem run_succ :
    run A cs (i.val + 1) = accumulate (run A cs i.val) i (cs i) := by
  rw [run, dite_eq_left i.isLt]

theorem run_basis :
    (run A cs (i.val + 1)).basis = (step (run A cs i.val).basis i (cs i)).basis := by
  rw [run_succ, accumulate, Tiny.cacheState_eq]

theorem run_change :
    (run A cs (i.val + 1)).change =
      (run A cs i.val).change * (step (run A cs i.val).basis i (cs i)).change := by
  rw [run_succ, accumulate, Tiny.cacheState_eq, Tiny.compose_eq]

variable {A cs i} {k : ℕ}

/-- The accumulated matrix certifies the integer coordinates at every
stage, without any correctness or nonsingularity hypothesis. -/
theorem run_coordinates (A : Basis m n) (cs : Changes n) (k : ℕ) :
    (run A cs k).basis = A * (run A cs k).change.map (Int.castRingHom ℚ) := by
  induction k with
  | zero =>
    rw [run_zero]
    change A = A * (1 : Change n).map (Int.castRingHom ℚ)
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
  | succ k ih =>
    by_cases hk : k < n
    · let j : Fin n := ⟨k, hk⟩
      rw [run_basis A cs j, run_change A cs j, Matrix.map_mul, ← Matrix.mul_assoc, ← ih]
      exact step_coordinates _ _ _
    · rw [run, dite_eq_right hk]
      exact ih

/-- Only earlier determinant conditions are needed for legal future queries. -/
theorem run_unimodular (A : Basis m n) (cs : Changes n)
    (hc : ∀ j : Fin n, j.val < k → |(cs j).det| = 1) :
    |(run A cs k).change.det| = 1 := by
  induction k with
  | zero =>
    rw [run_zero]
    change |(1 : Change n).det| = 1
    rw [Matrix.det_one, abs_one]
  | succ k ih =>
    have he := ih fun j hj => hc j (Nat.lt_succ_of_lt hj)
    by_cases hk : k < n
    · let j : Fin n := ⟨k, hk⟩
      rw [run_change A cs j, Matrix.det_mul, abs_mul, he, step_det,
        hc j (Nat.lt_succ_self _), one_mul]
    · rw [run, dite_eq_right hk]
      exact he

theorem run_represents (hA : LinearIndependent ℚ A.col)
    (hc : ∀ j : Fin n, j.val < k → |(cs j).det| = 1) : (run A cs k).Represents A := by
  have hu := run_unimodular A cs hc
  have coord := run_coordinates A cs k
  exact ⟨Tiny.change_independent hA coord hu,
    (columnLattice_eq_iff_unimodular hA).mpr ⟨_, hu, coord⟩, coord⟩

theorem queryAt_legal (hA : LinearIndependent ℚ A.col)
    (hc : ∀ j : Fin n, j.val < i.val → |(cs j).det| = 1) :
    0 < n - i.val ∧ LinearIndependent ℚ (queryAt A cs i).col :=
  query_legal (run_represents hA hc).independent i

/-- At each actual query strictly before the cut, the recorded matrix
is a unimodular completion of a normalized successful reply. -/
def SuccessfulThrough (A : Basis m n) (cs : Changes n) (k : ℕ) : Prop :=
  ∀ i : Fin n, i.val < k → Success (run A cs i.val).basis i (cs i)

theorem run_partial (hk : k ≤ n) (hs : SuccessfulThrough A cs k) :
    Partial (run A cs k).basis k := by
  induction k with
  | zero => exact partial_zero _
  | succ k ih =>
    let j : Fin n := ⟨k, hk⟩
    have h := ih (Nat.le_of_lt hk) (fun l hl => hs l (Nat.lt_succ_of_lt hl))
    rw [run_basis A cs j]
    exact (hs j (Nat.lt_succ_self k)).step_advance h

/-- No future guest change, even a singular one, alters an earlier GS vector. -/
theorem run_gs_stable (A : Basis m n) (cs : Changes n) (i : Fin n) (hik : i.val < k) :
    Exact.gs (run A cs k).basis i = Exact.gs (run A cs (i.val + 1)).basis i := by
  induction k with
  | zero => exact (Nat.not_lt_zero _ hik).elim
  | succ k ih =>
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hik) with h | h
    · by_cases hk : k < n
      · let j : Fin n := ⟨k, hk⟩
        rw [run_basis A cs j, step_gs, update_gs_before _ j _ i h]
        exact ih h
      · rw [run, dite_eq_right hk]
        exact ih h
    · rw [h]

/-- Read the final GS vector directly from the query and first column at
that stage. There is no condition on the rest of the transcript. -/
theorem run_gs (A : Basis m n) (cs : Changes n) (i : Fin n) :
    Exact.gs (run A cs n).basis i =
      latticeMap (queryAt A cs i) ((cs i).col (first i)) := by
  rw [run_gs_stable A cs i i.isLt, run_basis, step_gs, update_gs]
  rfl

theorem run_squares (A : Basis m n) (cs : Changes n) (i : Fin n) :
    squares (run A cs n).basis i =
      squared (queryAt A cs i) 0 ((cs i).col (first i)) := by
  rw [Projector.squares, run_gs, Exact.dot_eq, score_eq_dot]

theorem run_sizeReduced (A : Basis m n) (cs : Changes n) :
    IsSizeReduced (run A cs n).basis := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    change IsSizeReduced (run A cs ((Fin.last n).val + 1)).basis
    rw [run_basis A cs (Fin.last n)]
    exact step_sizeReduced _ _ _

/-- All inequalities have now been established, including in rank zero. -/
theorem run_reduced (hs : SuccessfulThrough A cs n) : Projector.Reduced (run A cs n).basis :=
  (partial_full_iff _).mp (run_partial le_rfl hs)

/-- The output is ready for the existing rational projector. Every
coefficient answer can be transported back on the original rectangular
input, for every target and every choice among nearest-point ties. -/
theorem run_spec (hA : LinearIndependent ℚ A.col) (hs : SuccessfulThrough A cs n) :
    let s := run A cs n
    (∀ j : Fin n, 0 < n - j.val ∧ LinearIndependent ℚ (queryAt A cs j).col) ∧
      s.Represents A ∧ |s.change.det| = 1 ∧ IsSizeReduced s.basis ∧
      Projector.Ready s.basis n ∧
      (∀ t : Fin m → ℚ, ∀ z : Coeff n,
        Nearest A t (push s.change z) ↔ Nearest s.basis t z) := by
  intro s
  have hc : ∀ j : Fin n, |(cs j).det| = 1 := fun j => (hs j j.isLt).unimodular
  have hr : s.Represents A := run_represents hA fun j _ => hc j
  have hu := hr.unimodular hA
  exact ⟨fun _ => queryAt_legal hA (fun j _ => hc j), hr, hu, run_sizeReduced _ _,
    ⟨hr.independent, run_reduced hs, le_rfl⟩, fun t => Tiny.nearest_push_iff t hr.coordinates hu⟩

#print axioms accumulate
#print axioms run
#print axioms queryAt

end CVPRelease.FlagStep
