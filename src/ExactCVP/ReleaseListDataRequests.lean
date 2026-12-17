import ExactCVP.ReleaseListDataBounds

/-! # Instantiating a family by descriptor components -/

namespace CVPRelease.ListData

open CVP.Parameters (Schedule cold hot labels table)
open Spec (Basis Coeff)
open RootReturn (Data)
open TrialTable (coldPairs hotPairs)
open GridSolve (decode)
open ActualTags (queries tolerance)
open RecPlan (fair)
open ForestInput (prefixOf count)
open SpineBudget (Original backwards coefficients)

variable {m n L : ℕ} {B : Basis m n} {t : Fin m → ℚ} {us : List (Coeff n)}
    {D : Data m n} {c : Schedule} {u v : Grid.Width}

/-- The direct request consumes the scheduled prefix at the original
target. There is no hot-pair premise on this branch. -/
theorem Family.direct (f : Family c B t us L) (hv : v ∈ coldPairs B c)
    (basis : D.A = B) (target : D.t = t) (moves : D.us = prefixOf B (cold c n) 4 us)
    (depth : D.d = cold c n) (allowance : D.a = n - labels c n)
    (num : D.x = v.1) (den : D.y = v.2) (b : D.b = 0) (q : D.q = 1) :
    Bounds c D L := by
  refine f.assemble basis (.inl ⟨depth, allowance, ?_, b, q⟩) ?_ ?_
  · rw [basis, num, den]
    exact hv
  · rw [moves, depth]
    exact f.short
  · intro mem
    rw [target, b, Int.cast_zero, zero_div, ← RationalChart.Exact.zero_eq]
    exact f.tables.direct _ mem

/-- Either tagged target uses the full movement table. The pair u sets
the tolerance, while the independent choice v sets the variance. -/
theorem Family.hot (f : Family c B t us L) (hu : u ∈ coldPairs B c) (hv : v ∈ hotPairs B c)
    (w : Fin n → Bool) (basis : D.A = B)
    (side : D.t = (queries B t w).1 ∨ D.t = (queries B t w).2) (moves : D.us = us)
    (depth : D.d = hot c n) (allowance : D.a = table n)
    (num : D.x = v.1) (den : D.y = v.2)
    (b : D.b = ((labels c n * u.1 : ℕ) : ℤ)) (q : D.q = (u.2 : ℤ)) :
    Bounds c D L := by
  have firstPair : u ∈ coldPairs D.A c := by
    rw [basis]
    exact hu
  refine f.assemble basis (.inr ⟨depth, allowance, ?_, u, firstPair, b, q⟩) ?_ ?_
  · rw [basis, num, den]
    exact hv
  · rw [moves, depth]
    exact f.long
  · intro mem
    have first : decode u ∈ GridSolve.widths B := by
      rw [GridSolve.decode_eq]
      exact (List.mem_filter.mp (f.pair (d := cold c n) hu).position).1
    obtain ⟨left, right⟩ := f.tables.warm c w _ first _ mem
    rw [b, q, FuelRate.margin_eq]
    rcases side with h | h
    · rw [h]
      exact left
    · rw [h]
      exact right

/-- Exact agreement between the raw marginal at a retained pair and the
run at the two descriptor words. The confidence used by the forest is six. -/
theorem raw_eq (num : D.x = v.1) (den : D.y = v.2) :
    GeneralForest.run fair D.d D.A D.t ((D.x : ℚ) / D.y) D.a (count n 4) 6 =
      ForestInput.raw D.A D.t (decode v) fair D.d D.a 4 := by
  rw [num, den, GridSolve.decode_eq]
  rfl

/-- Coefficients and length when the marginal is given by its pair on
the grid, with the exact same list on the descriptor side. -/
theorem Bounds.raw_pair (h : Bounds c D L) (num : D.x = v.1) (den : D.y = v.2)
    {raw : List (Coeff n)} (mem : raw ∈ (ForestInput.raw D.A D.t (decode v) fair D.d D.a 4).support) :
    raw.length ≤ count n 4 * Front.cap D.a D.d (Regime.pad n) ∧
    FinishRate.rowWidth raw ≤ coefficients n L := by
  rw [← raw_eq num den] at mem
  exact h.raw raw mem

/-- A caller observing the actual spine seed may use that variance
directly. The width assertion covers every coordinate, including on
rows that do not appear in the returned answer. -/
theorem Bounds.raw_variance (h : Bounds c D L) {raw : List (Coeff n)}
    (mem : raw ∈ (GeneralForest.run fair D.d D.A D.t (ListSpine.variance D) D.a
      (count n 4) 6).support) :
    raw.length ≤ count n 4 * Front.cap D.a D.d (Regime.pad n) ∧
    FinishRate.rowWidth raw ≤ coefficients n L ∧
    ∀ z ∈ raw, ∀ j, (z j).natAbs.size ≤ coefficients n L :=
  ⟨raw_length mem, (raw_bounds h.spine mem).2, raw_signed h.spine mem⟩

/-- The original certificate also applies when both arguments are
expressed as the tagged caller computes them, without reducing the inputs. -/
theorem Bounds.hot_ratios (h : Bounds c D L) (num : D.x = v.1) (den : D.y = v.2)
    (b : D.b = ((labels c n * u.1 : ℕ) : ℤ)) (q : D.q = (u.2 : ℤ)) :
    ListSpine.variance D = decode v ∧ (D.b : ℚ) / D.q = tolerance c n (decode u) ∧
    Original D.A D.t (decode v) (tolerance c n (decode u)) D.d D.a L (backwards D.A (decode v)) := by
  have r : ListSpine.variance D = decode v := by rw [variance_eq, num, den, GridSolve.decode_eq]
  have δ : (D.b : ℚ) / D.q = tolerance c n (decode u) := by rw [b, q, FuelRate.margin_eq]
  exact ⟨r, δ, by rw [← r, ← δ]; exact h.spine⟩

theorem Bounds.direct_ratios (h : Bounds c D L) (num : D.x = v.1) (den : D.y = v.2)
    (b : D.b = 0) :
    ListSpine.variance D = decode v ∧ (D.b : ℚ) / D.q = 0 ∧
    Original D.A D.t (decode v) 0 D.d D.a L (backwards D.A (decode v)) := by
  have r : ListSpine.variance D = decode v := by rw [variance_eq, num, den, GridSolve.decode_eq]
  have δ : (D.b : ℚ) / D.q = 0 := by rw [b, Int.cast_zero, zero_div]
  exact ⟨r, δ, by rw [← r, ← δ]; exact h.spine⟩

#print axioms Family.direct
#print axioms Family.hot
#print axioms raw_eq
#print axioms Bounds.raw_pair
#print axioms Bounds.raw_variance
#print axioms Bounds.hot_ratios
#print axioms Bounds.direct_ratios

end CVPRelease.ListData
