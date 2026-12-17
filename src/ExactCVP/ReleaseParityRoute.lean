import CVP.PoissonRoutes

/-!
# A single leaf of the ordered routed stream

Follow the actual child lists in root-to-leaf order. Each projection has
the law of the corresponding smaller routed stream, so the last digit
selects a list with the original per-leaf Poisson rate and mark law.
-/

namespace CVPRelease.Parity

open CVP CVP.PairStream CVP.PairMoments
open scoped NNReal ENNReal

variable {α : Type*} {m : ℕ}

/-- All values reaching one leaf in arrival order, including repeated marks.
The argument `k` counts inner digits after the root digit. -/
def leafValues : (k : ℕ) → (Fin (k + 1) → Digit m) → List (Record m α) → List α
  | 0, path, xs => Poisson.leafLists xs (path ⟨0, Nat.zero_lt_succ _⟩)
  | k + 1, path, xs =>
    leafValues k (fun i => path i.succ) (Poisson.children xs (path ⟨0, Nat.zero_lt_succ _⟩))

variable [NeZero m] (rate : ℝ≥0) (p : PMF α) (k : ℕ) (path : Fin (k + 1) → Digit m)

/-- Any test on the list at a fixed route has the same expectation as on
a single marked Poisson stream, at every depth including one. -/
theorem leaf_avg (f : List α → ℝ≥0∞) :
    avg (Poisson.routedStream m rate p k) (fun xs => f (leafValues k path xs)) =
      avg (Poisson.stream rate p) f := by
  induction k with
  | zero =>
    have h := Poisson.marginal (Poisson.stream rate p) _
      (Poisson.leaf_product rate p) (path 0) f
    rw [Poisson.avg_map] at h
    exact h
  | succ k ih =>
    have h := Poisson.marginal (Poisson.routedStream m rate p k) _
      (Poisson.child_product rate p k) (path 0)
      (fun ys => f (leafValues k (fun i => path i.succ) ys))
    rw [Poisson.avg_map] at h
    exact h.trans (ih _)

/-- The first intensity on a specified route, against any nonnegative
test on marks. The total counts positions even when values coincide. -/
theorem leaf_intensity (f : α → ℝ≥0∞) :
    avg (Poisson.routedStream m rate p k)
        (fun xs => total (leafValues k path xs) f) =
      ∑' y, (rate : ℝ≥0∞) * p y * f y := by
  refine (leaf_avg rate p k path (fun ys => total ys f)).trans ?_
  exact (Poisson.first_intensity rate p f).trans (by simp only [mul_assoc, ENNReal.tsum_mul_left])

/-- The expected length on one route is exactly the per-leaf rate. -/
theorem leaf_mean :
    avg (Poisson.routedStream m rate p k)
        (fun xs => ((leafValues k path xs).length : ℝ≥0∞)) = rate := by
  simpa only [total, List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one,
    ENNReal.tsum_mul_left, PMF.tsum_coe] using leaf_intensity rate p k path (fun _ => 1)

end CVPRelease.Parity
