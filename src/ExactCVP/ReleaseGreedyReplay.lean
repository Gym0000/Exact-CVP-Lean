import ExactCVP.ReleaseGreedyProgram

/-!
# The deterministic path of the greedy program

A tape at each proper cut suffices to recover the calls and all changes
of coordinates. Here the tapes can have arbitrary entries and lengths.
No solver or probability distribution is used for the safety invariant.
-/

namespace CVPRelease.Greedy

open Spec (Basis Coeff Nearest)
open CVPBase (LLLState IsSizeReduced)
open CVPBase.Distance (squared)
open SVPBoost (Tape)

variable {m n : ℕ}

/-- A separate list of optional answers of the correct width at each column. -/
abbrev Tapes (n : ℕ) := (i : Fin n) → Tape (n-i.val)

/-- Replay the program from the initial basis with the given answer lists. -/
def replay (A : Basis m n) (x : Tapes n) : ℕ → LLLState m n
  | 0 => Tiny.start A
  | j+1 =>
    let s := replay A x j
    if h : j < n then advance s ⟨j, h⟩ (x ⟨j, h⟩) else s

variable (A : Basis m n) (x : Tapes n) (i : Fin n)

/-- The actual matrix passed to every call in this batch. -/
def query : Basis m (n-i.val) := Projector.image (replay A x i.val).basis i.val

def winner : Coeff (n-i.val) :=
  SVPBoost.greedy (replay A x i.val).basis i tie (x i)

/-- The computed suffix matrices, in the original suffix order. -/
def changes : FlagStep.Changes n := fun j => Pivot.pivot (winner A x j)

theorem replay_succ :
    replay A x (i.val + 1) = advance (replay A x i.val) i (x i) := by
  rw [replay, dite_eq_left i.isLt]

/-- Future tapes and the current tape cannot affect the current request. -/
theorem replay_congr {x y : Tapes n} {j : ℕ}
    (h : ∀ a : Fin n, a.val < j → x a = y a) :
    replay A x j = replay A y j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e := ih (fun a ha => h a (Nat.lt_succ_of_lt ha))
    by_cases hj : j < n
    · let a : Fin n := ⟨j, hj⟩
      rw [replay_succ A x a, replay_succ A y a, e, h a (Nat.lt_succ_self j)]
    · rw [replay, dite_eq_right hj, replay, dite_eq_right hj, e]

theorem replay_eq_run (j : ℕ) :
    replay A x j = FlagStep.run A (changes A x) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    by_cases hj : j < n
    · let a : Fin n := ⟨j, hj⟩
      rw [replay_succ A x a, advance_eq, FlagStep.run_succ A (changes A x) a, ← ih]
      rfl
    · rw [replay, dite_eq_right hj, FlagStep.run, dite_eq_right hj, ih]

theorem query_eq_queryAt : query A x i = FlagStep.queryAt A (changes A x) i := by
  rw [query, replay_eq_run, FlagStep.queryAt]

/-- The C5 completion is unimodular regardless of shortestness. -/
theorem changes_unimodular : |(changes A x i).det| = 1 :=
  Int.isUnit_iff_abs_eq.mp (Pivot.pivot_unit _)

theorem replay_represents (hA : LinearIndependent ℚ A.col) (j : ℕ) :
    (replay A x j).Represents A := by
  rw [replay_eq_run]
  exact FlagStep.run_represents hA (fun a _ => changes_unimodular A x a)

theorem query_legal (hA : LinearIndependent ℚ A.col) :
    0 < n - i.val ∧ LinearIndependent ℚ (query A x i).col :=
  FlagStep.query_legal (replay_represents A x hA i.val).independent i

theorem winner_safe (hA : LinearIndependent ℚ A.col) :
    SVPBoost.Safe (query A x i) (SVPBoost.remaining i.isLt) (winner A x i) ∧
    squared (query A x i) 0 (winner A x i) ≤ Projector.squares (replay A x i.val).basis i :=
  SVPBoost.greedy_safe _ i (replay_represents A x hA i.val).independent tie (x i)

/-- The flag update and the full-matrix embedding used by the C5 bound agree
entry by entry on the prefix and the suffix. -/
theorem block_eq_embed (C : Tiny.Change (n-i.val)) :
    FlagStep.block i C = Pivot.embed n i.val C := by
  ext a b
  rcases lt_or_ge b.val i.val with hb | hb
  · rw [Pivot.embed_prefix C a b hb]
    change (FlagStep.block i C).col b a = _
    rw [FlagStep.block_prefix i C b hb]
    simp [Pi.single_apply, Matrix.one_apply]
  · let t : Fin (n-i.val) := ⟨b.val-i.val, Nat.sub_lt_sub_right hb b.isLt⟩
    have e : Pick.offset i.val t = b := Fin.ext (Nat.add_sub_of_le hb)
    rw [← e, Pivot.embed_suffix]
    exact congrFun (FlagStep.block_suffix i C t) a

theorem pivot_update (z : Coeff (n-i.val)) :
    FlagStep.update A i (Pivot.pivot z) = Pivot.update A i.val z := by
  rw [FlagStep.update, block_eq_embed]
  rfl

theorem replay_basis :
    (replay A x (i.val+1)).basis =
      CVPBase.sizeReduce (Pivot.update (replay A x i.val).basis i.val (winner A x i)) := by
  rw [replay_succ, advance_eq, FlagStep.accumulate, Tiny.cacheState_eq]
  change (FlagStep.step (replay A x i.val).basis i (Pivot.pivot (winner A x i))).basis = _
  rw [FlagStep.step_basis, pivot_update]

/-- Every original uniform bound on squared GS lengths holds throughout
the run. Clipping against the first projected column suffices for this. -/
theorem replay_squares_bound (hA : LinearIndependent ℚ A.col) {q : ℚ}
    (hold : ∀ a, Projector.squares A a ≤ q) (j : ℕ) :
    ∀ a, Projector.squares (replay A x j).basis a ≤ q := by
  induction j with
  | zero => exact hold
  | succ j ih =>
    by_cases hj : j < n
    · let a : Fin n := ⟨j, hj⟩
      rw [replay_basis A x a, FlagStep.squares_sizeReduce]
      exact Pivot.squares_bound _ _ _ ((winner_safe A x a hA).2.trans (ih a)) ih
    · rw [replay, dite_eq_right hj]
      exact ih

/-- Guarantees of the returned state, independently of the outcome of every call. -/
structure Output (A : Basis m n) (s : LLLState m n) : Prop where
  represents : s.Represents A
  unimodular : |s.change.det| = 1
  nearest : ∀ t : Fin m → ℚ, ∀ z : Coeff n,
    Nearest A t (Tiny.push s.change z) ↔ Nearest s.basis t z
  sizeReduced : IsSizeReduced s.basis
  squares : ∀ q : ℚ, (∀ a, Projector.squares A a ≤ q) →
    ∀ a, Projector.squares s.basis a ≤ q

theorem replay_output (hA : LinearIndependent ℚ A.col) : Output A (replay A x n) := by
  have rep := replay_represents A x hA n
  have hu := rep.unimodular hA
  refine ⟨rep, hu, fun t => Tiny.nearest_push_iff t rep.coordinates hu, ?_,
    fun _ h => replay_squares_bound A x hA h n⟩
  rw [replay_eq_run]
  exact FlagStep.run_sizeReduced _ _

#print axioms Tapes
#print axioms replay
#print axioms query
#print axioms winner
#print axioms changes
#print axioms replay_succ
#print axioms replay_congr
#print axioms replay_eq_run
#print axioms query_eq_queryAt
#print axioms changes_unimodular
#print axioms replay_represents
#print axioms query_legal
#print axioms winner_safe
#print axioms block_eq_embed
#print axioms pivot_update
#print axioms replay_basis
#print axioms replay_squares_bound
#print axioms Output
#print axioms replay_output

end CVPRelease.Greedy
