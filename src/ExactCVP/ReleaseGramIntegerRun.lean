import ExactCVP.ReleaseGramIntegerDivision

/-!
# The full integer table at every cut

Each unconsumed column and the target use the current Gram determinant.
A consumed column retains its value from just before it became the pivot.
-/

namespace CVPRelease.GramInteger

open GramCore CVPBase RationalChart
open scoped Matrix

variable {m n k l : ℕ} {A : Data m n} {t : Column m} {i j : Fin n}
  {s : Table m n} {hk : k ≤ n}

/-- The semantic invariant includes both parts of the column table. -/
structure Correct (A : Data m n) (t : Column m) (hk : k ≤ n) (s : Table m n) : Prop where
  denom : (s.denom : ℚ) = prefixGramDet (basis A) k hk
  cols : ∀ j : Fin n, k ≤ j.val → Scaled A hk (A j) (s.cols j)
  target : Scaled A hk t s.target
  frozen : ∀ j : Fin n, j.val < k → Scaled A j.isLt.le (A j) (s.cols j)

/-- Exact arithmetic and preservation across a transition from `s` to `s'`. -/
structure ExactStep (A : Data m n) (t : Column m) (i : Fin n)
    (s s' : Table m n) : Prop where
  pivot : s'.denom = dot (s.cols i) (A i)
  positive : 0 < s'.denom
  preserve : ∀ j, j ≤ i → s'.cols j = s.cols j
  cols : ∀ j, i < j →
    ExactUpdate s.denom s'.denom (s.cols i) (A j) (s.cols j) (s'.cols j)
  target : ExactUpdate s.denom s'.denom (s.cols i) t s.target s'.target

theorem Correct.denom_int (h : Correct A t hk s) :
    s.denom = ((prefixCols A hk)ᵀ * prefixCols A hk).det :=
  Int.cast_injective (α := ℚ) (h.denom.trans (cast_prefix_det A hk).symm)

theorem Correct.positive (h : Correct A t hk s) (hA : LinearIndependent ℚ (basis A).col) :
    0 < s.denom := by
  rw [h.denom_int]
  exact prefix_det_pos hA hk

theorem Correct.zero (A : Data m n) (t : Column m) :
    Correct A t (Nat.zero_le n) (run A t 0) := by
  refine ⟨?_, fun j _ => Scaled.zero A (A j), Scaled.zero A t, fun j hj => ?_⟩
  · rw [run, prefixGramDet_zero, Int.cast_one]
  · exact (Nat.not_lt_zero j.val hj).elim

/-- The pivot itself is also left in place. This uses no rank assumption. -/
theorem step_preserve (A : Data m n) (t : Column m) (s : Table m n) (hji : j ≤ i) :
    (step A t i s).cols j = s.cols j := by
  simp only [step, ite_eq_right (not_lt.mpr hji)]

theorem step_later (A : Data m n) (t : Column m) (s : Table m n) (hij : i < j) :
    (step A t i s).cols j =
      project s.denom (dot (s.cols i) (A i)) (s.cols i) (A j) (s.cols j) := by
  simp only [step, ite_eq_left hij]

/-- Advance the invariant and certify every division performed in the step. -/
theorem Correct.advance (h : Correct A t i.isLt.le s)
    (hA : LinearIndependent ℚ (basis A).col) :
    Correct A t i.isLt (step A t i s) ∧ ExactStep A t i s (step A t i s) := by
  have hv := h.cols i le_rfl
  have ht := hv.update hA h.denom h.target
  have later (j : Fin n) (hij : i < j) :
      ExactUpdate s.denom (dot (s.cols i) (A i)) (s.cols i) (A j) (s.cols j)
          ((step A t i s).cols j) ∧
        Scaled A i.isLt (A j) ((step A t i s).cols j) := by
    rw [step_later A t s hij]
    exact hv.update hA h.denom (h.cols j (Fin.le_def.mp hij.le))
  refine ⟨⟨hv.diagonal, fun j hj => (later j hj).2, ht.2, ?_⟩,
    ⟨rfl, hv.diagonal_pos hA, fun _ hj => step_preserve A t s hj,
      fun j hj => (later j hj).1, ht.1⟩⟩
  intro j hj
  have hji : j ≤ i := Nat.le_of_lt_succ hj
  rw [step_preserve A t s hji]
  rcases hji.eq_or_lt with he | hlt
  · subst j
    exact hv
  · exact h.frozen j hlt

/-- Simultaneous correctness for all cuts up to and including the full cut. -/
theorem run_correct (hA : LinearIndependent ℚ (basis A).col) (t : Column m) (hk : k ≤ n) :
    Correct A t hk (run A t k) := by
  induction k with
  | zero => exact Correct.zero A t
  | succ k ih =>
    let i : Fin n := ⟨k, hk⟩
    rw [run_succ A t i]
    exact ((ih i.isLt.le).advance (i := i) hA).1

/-- The intermediate states here are precisely the states of the supplied program. -/
theorem run_step_exact (hA : LinearIndependent ℚ (basis A).col) (t : Column m) (i : Fin n) :
    ExactStep A t i (run A t i.val) (run A t (i.val + 1)) := by
  rw [run_succ]
  exact ((run_correct hA t i.isLt.le).advance (i := i) hA).2

/-- Once a column reaches its pivot position it never changes, including
during calls past the end of the table. -/
theorem run_frozen (A : Data m n) (t : Column m) (hj : j.val ≤ k) (hkl : k ≤ l) :
    (run A t l).cols j = (run A t k).cols j := by
  induction l, hkl using Nat.le_induction with
  | base => rfl
  | succ l hl ih =>
    by_cases h : l < n
    · rw [run_succ A t ⟨l, h⟩, step_preserve A t _ (show j ≤ (⟨l, h⟩ : Fin n) from hj.trans hl)]
      exact ih
    · rw [run, dite_eq_right h]
      exact ih

/-- After all pivots have been processed the whole table is constant. -/
theorem run_stable (A : Data m n) (t : Column m) (hk : n ≤ k) :
    run A t k = run A t n := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [run, dite_eq_right (not_lt.mpr hk)]
    exact ih

end CVPRelease.GramInteger
