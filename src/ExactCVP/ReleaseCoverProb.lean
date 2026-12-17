import ExactCVP.ReleaseCoverSelect

/-!
# Independent trees and simultaneous coverage

The product is over entire executions. A single tree may emit many correlated
points, or none. Only the miss probability for one fixed point factors.
-/

noncomputable section
namespace CVPRelease.Cover

open GDD.Prob

variable {α β : Type*} {N n : ℕ}

/-- Every point in the requested table occurs in the observations. -/
def Covers (A : Finset α) (xs : List α) : Prop := ∀ v ∈ A, v ∈ xs

/-- Product formula for an arbitrary event required at every independent draw. -/
theorem iid_all (μ : PMF β) (D : Set β) (R : ℕ) :
    eventProb (iidList μ R) {xs | ∀ x ∈ xs, x ∈ D} = eventProb μ D ^ R := by
  classical
  induction R with
  | zero =>
    rw [iidList_zero, eventProb, PMF.toOuterMeasure_pure_apply]
    simp
  | succ R ih =>
    rw [iidList_succ, eventProb_bind, pow_succ', ← ih, eventProb_eq_tsum_weighted μ D,
      ← tsum_mul_right]
    refine tsum_congr fun x => ?_
    rw [eventProb_map]
    by_cases hx : x ∈ D
    · have he : List.cons x ⁻¹' {xs : List β | ∀ y ∈ xs, y ∈ D} =
          {xs | ∀ y ∈ xs, y ∈ D} := by ext xs; simp [hx]
      rw [he, Set.indicator_of_mem hx, mul_one]
    · have he : List.cons x ⁻¹' {xs : List β | ∀ y ∈ xs, y ∈ D} = ∅ := by
        ext xs
        simp [hx]
      rw [he, eventProb_empty, Set.indicator_of_notMem hx, mul_zero, zero_mul]

variable (μ : PMF (Batch N n)) (one : Batch N n → List α)

/-- Exact single-point miss law, including zero repetitions. -/
theorem miss_eq_pow (v : α) (R : ℕ) :
    eventProb (iidList μ R) {h | v ∉ collect one h} =
      (1 - eventProb μ {xs | v ∈ one xs}) ^ R := by
  rw [← eventProb_compl, ← iid_all]
  congr 1
  ext h
  simp [mem_collect]

/-- Exponential tail for a fixed point. No independence between outputs of
the same execution enters the argument. -/
theorem miss_le_exp (v : α) (R : ℕ) {p : ℝ}
    (hit : p ≤ eventProb μ {xs | v ∈ one xs}) :
    eventProb (iidList μ R) {h | v ∉ collect one h} ≤ Real.exp (R * -p) := by
  rw [miss_eq_pow, Real.exp_nat_mul]
  apply pow_le_pow_left₀ (sub_nonneg.mpr (eventProb_le_one _ _))
  exact le_trans (by linarith only [hit]) (Real.add_one_le_exp (-p))

/-- Failure means at least one member is missing. Union bound over the
full finite table, with the same execution law for every member. -/
theorem miss_set_le (A : Finset α) (R : ℕ) {p : ℝ}
    (hit : ∀ v ∈ A, p ≤ eventProb μ {xs | v ∈ one xs}) :
    eventProb (iidList μ R) {h | ¬ Covers A (collect one h)} ≤
      A.card * Real.exp (R * -p) := by
  classical
  let miss := fun v : α => {h : List (Batch N n) | v ∉ collect one h}
  have eq : {h | ¬ Covers A (collect one h)} = ⋃ v ∈ A, miss v := by
    ext h
    simp [Covers, miss]
  rw [eq]
  refine (eventProb_biUnion_le _ A miss).trans ?_
  calc
    _ ≤ ∑ _v ∈ A, Real.exp (R * -p) :=
      Finset.sum_le_sum fun v hv => miss_le_exp μ one v R (hit v hv)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Drawing the outputs independently is equivalent to running the tree on
independent raw batches. This also identifies the law for a flattened list. -/
theorem iid_collect (R : ℕ) :
    (iidList μ R).map (collect one) = (iidList (μ.map one) R).map List.flatten := by
  rw [← Routed.same_iid, ← Routed.same_iid, CVP.Poisson.iid_map, PMF.map_comp]
  rfl

end CVPRelease.Cover
