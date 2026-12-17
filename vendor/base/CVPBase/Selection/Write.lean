/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Selection.Program

/-!
# Writing a contiguous score table

A producer appends one computed score with a real indirect store. The
resulting layout is the same predicate used by the first-minimum scan.
No condition is imposed on the previous contents of the destination.
-/

@[expose] public section

namespace CVPBase.Selection.Program
open CVPMachine.Algorithm CVPBase.RAM

/-- An empty prefix can start in arbitrary memory. -/
theorem ScoresAt.nil (m : Memory) (b : ℕ) : ScoresAt m b [] := by
  intro i x hi
  simp at hi

/-- Store the next score and extend the verified prefix by one cell.
The charge accounts for both register addresses, the pointer and the score.
The explicit update identifies the only cell that can have changed. -/
theorem ScoresAt.store_next {m : Memory} {b : ℕ} {xs : List ℤ} {x : ℤ}
    {P : Program} {pc p src limit : ℕ} (data : ScoresAt m b xs)
    (fetch : P[pc]? = some (.store p src)) (ptr : m p = ↑(b + xs.length))
    (value : m src = x) (bound : b + xs.length < limit) :
    Path P limit (1 + addressBits p + addressBits src + (b + xs.length).size + bits x)
      pc m (pc + 1) (m.update (b + xs.length) x) 1 ∧
    ScoresAt (m.update (b + xs.length) x) b (xs ++ [x]) := by
  subst x
  constructor
  · refine .store fetch ptr bound ?_
    change 1 + addressBits p + addressBits src + bits (m p) + bits (m src) ≤ _
    rw [ptr]
    exact le_rfl
  · intro i y hi
    by_cases h : i < xs.length
    · rw [List.getElem?_append_left h] at hi
      rw [Finsupp.update_apply, ite_eq_right (by omega)]
      exact data i y hi
    · have hi' := (List.getElem?_eq_some_iff.mp hi).choose
      simp only [List.length_append, List.length_singleton] at hi'
      obtain rfl : i = xs.length := by omega
      rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hi
      simpa using Option.some.inj hi

end CVPBase.Selection.Program
