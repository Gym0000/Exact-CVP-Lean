module

public import Mathlib.Data.List.Basic

@[expose] public section

namespace CVP.BurstStream

variable {α : Type*}

/-- (inspected bursts, emitted records, emitted list). -/
def run : ℕ → List (List α) → ℕ × ℕ × List α
  | 0, _ => (0, 0, [])
  | _ + 1, [] => (0, 0, [])
  | b + 1, x :: xs =>
    let p := x.take (b + 1)
    let r := run (b + 1 - p.length) xs
    (r.1 + 1, p.length + r.2.1, p ++ r.2.2)

/-- Taking from a concatenation consumes the first prefix's length. -/
private theorem take_split (x y : List α) (b : ℕ) :
    (x ++ y).take b =
      x.take b ++ y.take (b - (x.take b).length) := by
  induction x generalizing b with
  | nil => simp
  | cons a x ih =>
    cases b with
    | zero => simp
    | succ b =>
      change a :: (x ++ y).take b =
        a :: (x.take b ++ y.take ((b + 1) - ((x.take b).length + 1)))
      rw [Nat.succ_sub_succ_eq_sub, ih]

/-- All four streaming guarantees, by structural induction on the bursts. -/
theorem run_spec (b : ℕ) (xs : List (List α)) :
    (run b xs).2.2 = xs.flatten.take b ∧
    (run b xs).2.1 = min b xs.flatten.length ∧
    (run b xs).1 ≤ xs.length ∧
    (b > xs.flatten.length → (run b xs).1 = xs.length) := by
  induction xs generalizing b with
  | nil =>
    cases b <;> simp [run]
  | cons x xs ih =>
    cases b with
    | zero => simp [run]
    | succ b =>
      obtain ⟨ho, he, hi, ha⟩ :=
        ih (b + 1 - (x.take (b + 1)).length)
      simp only [run, List.flatten_cons, List.length_append, List.length_cons]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [ho, take_split]
      · rw [he]
        simp only [List.length_take]
        omega
      · omega
      · intro h
        have hr :
            b + 1 - (x.take (b + 1)).length > xs.flatten.length := by
          rw [List.length_take]
          omega
        rw [ha hr]

theorem run_output (b : ℕ) (xs : List (List α)) :
    (run b xs).2.2 = xs.flatten.take b :=
  (run_spec b xs).1

theorem run_emitted (b : ℕ) (xs : List (List α)) :
    (run b xs).2.1 = min b xs.flatten.length :=
  (run_spec b xs).2.1

theorem run_inspected_le (b : ℕ) (xs : List (List α)) :
    (run b xs).1 ≤ xs.length :=
  (run_spec b xs).2.2.1

theorem run_inspected_eq (b : ℕ) (xs : List (List α))
    (h : b > xs.flatten.length) :
    (run b xs).1 = xs.length :=
  (run_spec b xs).2.2.2 h

/-- Once the prefix exhausts the quota, any suffix is unobservable,
    including in the inspected-burst count. -/
theorem run_prefix (b : ℕ) (xs ys : List (List α))
    (h : b ≤ xs.flatten.length) :
    run b (xs ++ ys) = run b xs := by
  induction xs generalizing b with
  | nil =>
    simp at h
    subst b
    simp [run]
  | cons x xs ih =>
    cases b with
    | zero => simp [run]
    | succ b =>
      simp only [List.flatten_cons, List.length_append] at h
      have hr :
          b + 1 - (x.take (b + 1)).length ≤ xs.flatten.length := by
        rw [List.length_take]
        omega
      have ht := ih (b + 1 - (x.take (b + 1)).length) hr
      simp only [List.cons_append, run, ht]

end CVP.BurstStream
