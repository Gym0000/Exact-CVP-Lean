import ExactCVP.ReleaseSignedPrice
import ExactCVP.ReleaseSplit
import ExactCVP.ReleaseEdge

/-! # Left-to-right selection of lifted replies -/

namespace CVPRelease.Incumbent

open CVP.Checks.AVW.Minimum (Coord)
open CVP.Checks.AVW.Vectors (TripleIndex)
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun)

variable {α : Type} {a b c T : ℕ}

theorem prefer_right (f : α → ℤ) (x : Option α) :
    Split.prefer f x none = x := by cases x <;> rfl

/-- Associativity respects the identity of the first minimizer even on ties. -/
theorem prefer_assoc (f : α → ℤ) (x y z : Option α) :
    Split.prefer f (Split.prefer f x y) z = Split.prefer f x (Split.prefer f y z) := by
  cases x with
  | none => rfl
  | some x =>
    cases y with
    | none => rfl
    | some y =>
      cases z with
      | none => rw [prefer_right, prefer_right]
      | some z =>
        by_cases h : f x ≤ f y
        · by_cases k : f y ≤ f z
          · simp [Split.prefer, h, k, h.trans k]
          · simp [Split.prefer, h, k]
        · by_cases k : f y ≤ f z
          · simp [Split.prefer, h, k]
          · have l : ¬ f x ≤ f z := by omega
            simp [Split.prefer, h, k, l]

theorem foldl_prefer (f : α → ℤ) (xs : List (Option α)) (q : Option α) :
    xs.foldl (Split.prefer f) q = Split.prefer f q (Split.best f xs) := by
  induction xs generalizing q with
  | nil => exact (prefer_right f q).symm
  | cons x xs ih =>
    rw [List.foldl_cons, ih, prefer_assoc]
    rfl

theorem foldl_best (f : α → ℤ) (xs : List (Option α)) :
    xs.foldl (Split.prefer f) none = Split.best f xs :=
  foldl_prefer f xs none

variable (S : Split.Search a b c T)
abbrev Reply (a b c T : ℕ) := Split.BlockId a b c T × Option (Coord T)

def liftReply (e : Reply a b c T) := S.candidate e.1 e.2

def update (q : Option (TripleIndex a b c)) (e : Reply a b c T) :=
  Split.prefer S.key q (liftReply S e)

/-- The invariant after any prefix starts with an arbitrary previous incumbent. -/
theorem foldl_update (xs : List (Reply a b c T)) (q : Option (TripleIndex a b c)) :
    xs.foldl (update S) q = (xs.map (liftReply S)).foldl (Split.prefer S.key) q := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem foldl_choose (xs : List (Reply a b c T)) :
    (xs.foldl (update S) none).getD S.fallback = S.choose (xs.map (liftReply S)) := by
  rw [foldl_update, foldl_best]
  rfl

theorem missing_iff (xs : List (Reply a b c T)) :
    xs.foldl (update S) none = none ↔ ∀ e ∈ xs, e.2 = none := by
  rw [foldl_update, foldl_best, Split.best_none_iff, List.forall_mem_map]
  simp [liftReply, Split.Search.candidate]

/-- Chronological projection of the actual transcript, with no conditions on success. -/
def replies {σ : Type} (xs : List (S.Record σ)) : List (Reply a b c T) :=
  xs.map fun e => (e.block, e.run.result)

theorem records_choose {σ : Type} (xs : List (S.Record σ))
    (order : xs.map Split.Search.Record.block = Split.schedule a b c T) :
    (replies S xs).map Prod.fst = Split.schedule a b c T ∧
    ((replies S xs).foldl (update S) none).getD S.fallback = S.output xs := by
  rw [foldl_choose, replies, List.map_map, List.map_map]
  exact ⟨order, rfl⟩

#print axioms update
#print axioms prefer_assoc
#print axioms foldl_choose
#print axioms records_choose

end CVPRelease.Incumbent
