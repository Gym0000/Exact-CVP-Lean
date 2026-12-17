import ExactCVP.ReleaseNext

/-!
# Iterating the rational projection step

A frame records a call, including its result. Its input array is a slice of
the original data, addressed by the cumulative number of discarded columns.
Only the slice changes size. Every search uses the same original budget.
-/

namespace CVPRelease.Spine

open Pick

/-- One call on the suffix starting at `start`. The type of the result
bounds the local cut by the number of columns left at that position. -/
structure Frame (m : ℕ) where
  start : ℕ
  variance : ℚ
  result : Next.Result (m - start)

variable {m n : ℕ} (xs : Fin m → ℚ)

namespace Frame

variable (f : Frame m)

/-- Rank on entry. -/
def cols : ℕ := m - f.start

/-- Number of columns removed by this call alone. -/
def cut : ℕ := f.result.cut.val

/-- First original index remaining after the projection. -/
def finish : ℕ := f.start + f.cut

/-- Rank on exit. -/
def remaining : ℕ := m - f.finish

/-- The ordered rational input to this call. -/
def data : Fin f.cols → ℚ := suffixData xs f.start

theorem cut_le : f.cut ≤ f.cols := Nat.le_of_lt_succ f.result.cut.isLt

theorem finish_le (ha : f.start ≤ m) : f.finish ≤ m := by
  have h := f.cut_le
  unfold finish
  unfold cols at h
  omega

theorem remaining_eq : f.remaining = f.cols - f.cut :=
  (Nat.sub_sub m f.start f.cut).symm

theorem none_iff (h : f.result = Next.step (f.data xs) f.variance n) :
    f.result.variance = none ↔ f.cut = f.cols := by
  have hle := f.cut_le
  unfold cut at *
  rw [h] at hle ⊢
  change afterCut (f.data xs) f.variance n _ _ = none ↔ _
  rw [afterCut_none_iff]
  exact ⟨fun h' => le_antisymm hle h', fun h' => h'.ge⟩

end Frame

/-- Perform a single search on the exact tail of the original input. -/
def call (a : ℕ) (v : ℚ) (n : ℕ) : Frame m :=
  ⟨a, v, Next.step (suffixData xs a) v n⟩

/-- The fuel bounds the number of calls, including the final full cut.
Recursion occurs only when the computed result supplies a variance. -/
def run (n : ℕ) : ℕ → ℕ → ℚ → List (Frame m)
  | 0, _, _ => []
  | fuel + 1, a, v =>
    let f := call xs a v n
    f :: match f.result.variance with
         | none => []
         | some u => run n fuel f.finish u

/-- Execute the projection spine. The extra call allows an initial zero cut
and also gives one terminal frame for the empty input. -/
def plan (sSq : ℚ) (n : ℕ) : List (Frame m) :=
  run xs n (m + 1) 0 sSq

theorem head_run (n fuel a : ℕ) (v : ℚ) :
    (run xs n (fuel + 1) a v).head? = some (call xs a v n) := by
  rw [run]
  rfl

theorem head_plan (sSq : ℚ) (n : ℕ) :
    (plan xs sSq n).head? = some (call xs 0 sSq n) :=
  head_run xs n m 0 sSq

theorem initial_result (sSq : ℚ) (n : ℕ) :
    (call xs 0 sSq n).result = Next.step xs sSq n := by
  have h : suffixData xs 0 = xs := by
    funext j
    exact congrArg xs (Fin.ext (Nat.zero_add j.val))
  exact congrArg (fun ys => Next.step ys sSq n) h

theorem length_run_le (n fuel a : ℕ) (v : ℚ) :
    (run xs n fuel a v).length ≤ fuel := by
  induction fuel generalizing a v with
  | zero => simp [run]
  | succ k ih =>
    rw [run, List.length_cons]
    apply Nat.succ_le_succ
    split
    · exact Nat.zero_le _
    · exact ih _ _

theorem length_plan (sSq : ℚ) (n : ℕ) :
    0 < (plan xs sSq n).length ∧ (plan xs sSq n).length ≤ m + 1 := by
  refine ⟨?_, length_run_le xs n (m + 1) 0 sSq⟩
  rw [plan, run, List.length_cons]
  exact Nat.succ_pos _

theorem plan_empty (xs₀ : Fin 0 → ℚ) (sSq : ℚ) (n : ℕ) :
    plan xs₀ sSq n = [call xs₀ 0 sSq n] ∧
    (call xs₀ 0 sSq n).cut = 0 ∧ (call xs₀ 0 sSq n).result.variance = none := by
  have h := Next.empty_step xs₀ sSq n
  rw [Frame.cut, initial_result]
  exact ⟨by simp [plan, run, initial_result, h.2], h⟩

end CVPRelease.Spine
