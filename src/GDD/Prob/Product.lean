module

public import GDD.Prob.Kernel
public import GDD.Prob.Target

/-! Independent samples as a list, with the real batch target used by `GDD.Spec`. -/

public section

noncomputable section

namespace GDD.Prob

variable {α : Type*}

/-- Draw `k` independent samples from `μ` in order. -/
def iidList (μ : PMF α) : ℕ → PMF (List α)
  | 0 => PMF.pure []
  | k + 1 => μ.bind fun x => (iidList μ k).map (List.cons x)

@[simp] theorem iidList_zero (μ : PMF α) : iidList μ 0 = PMF.pure [] := by
  rw [iidList]

theorem iidList_succ (μ : PMF α) (k : ℕ) :
    iidList μ (k + 1) = μ.bind fun x => (iidList μ k).map (List.cons x) := by
  rw [iidList]

theorem iidList_cons_apply (μ : PMF α) (k : ℕ) (x : α) (xs : List α) :
    iidList μ (k + 1) (x :: xs) = μ x * iidList μ k xs := by
  classical
  rw [iidList_succ, PMF.bind_apply, tsum_eq_single x]
  · rw [map_apply_of_injective _ List.cons_injective]
  · intro y hy
    simp [PMF.map_apply, Ne.symm hy]

/-- The batch has zero mass off the specified length and product mass on that length. -/
theorem iidList_apply (μ : PMF α) (k : ℕ) (xs : List α) :
    iidList μ k xs = if xs.length = k then (xs.map fun x => μ x).prod else 0 := by
  classical
  induction k generalizing xs with
  | zero => cases xs <;> simp [PMF.pure_apply]
  | succ k ih =>
      cases xs with
      | nil => simp [iidList_succ, PMF.map_apply]
      | cons x xs =>
          rw [iidList_cons_apply, ih]
          by_cases h : xs.length = k <;> simp [h]

theorem iidList_apply_toReal (μ : PMF α) (k : ℕ) (xs : List α) :
    (iidList μ k xs).toReal =
      if xs.length = k then (xs.map fun x => (μ x).toReal).prod else 0 := by
  have hprod (l : List α) : (l.map fun x => μ x).prod.toReal = (l.map fun x => (μ x).toReal).prod := by
    induction l with
    | nil => simp
    | cons x l ih => simp [ENNReal.toReal_mul, ih]
  rw [iidList_apply]
  split_ifs with h
  · exact hprod xs
  · exact ENNReal.toReal_zero

/-- The TV cost of replacing a law in all `k` independent draws is at most `k` times its TV cost. -/
theorem tvDist_iidList_le (μ ν : PMF α) (k : ℕ) :
    tvDist (iidList μ k) (iidList ν k) ≤ (k : ℝ) * tvDist μ ν := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [iidList_succ, iidList_succ, Nat.cast_succ, add_mul, one_mul, add_comm]
      exact tvDist_bind_le_add μ ν _ _ (fun x _ => (tvDist_map_le _ _ (List.cons x)).trans ih)

theorem listProb_eq_mass {n : ℕ} (D : (Fin n → ℚ) → ℝ) (hD : ∀ x, 0 ≤ D x)
    (hs : HasSum D 1) (k : ℕ) :
    Spec.listProb D k = fun xs => (iidList (pmfOfReal D hD hs) k xs).toReal := by
  funext xs
  rw [iidList_apply_toReal, Spec.listProb]
  simp only [pmfOfReal_apply_toReal]

theorem tvLe_iidList {n k : ℕ} {μ : PMF (Fin n → ℚ)} {D : (Fin n → ℚ) → ℝ} {ε : ℝ}
    (hD : ∀ x, 0 ≤ D x) (hs : HasSum D 1) (h : Spec.TVLe μ D ε) :
    Spec.TVLe (iidList μ k) (Spec.listProb D k) ((k : ℝ) * ε) := by
  rw [listProb_eq_mass D hD hs, tvLe_iff_tvDist_le]
  exact (tvDist_iidList_le μ (pmfOfReal D hD hs) k).trans (mul_le_mul_of_nonneg_left
    ((tvLe_iff_tvDist_pmfOfReal_le μ D hD hs ε).1 h) (Nat.cast_nonneg k))

/-- The independent-batch bound with the `Option` decoding convention of `BatchSpec`. -/
theorem tvLe_iidList_some {n k : ℕ} {μ : PMF (Fin n → ℚ)} {D : (Fin n → ℚ) → ℝ} {ε : ℝ}
    (hD : ∀ x, 0 ≤ D x) (hs : HasSum D 1) (h : Spec.TVLe μ D ε) :
    Spec.TVLe ((iidList μ k).map some) (Spec.optProb (Spec.listProb D k)) ((k : ℝ) * ε) := by
  let ν := iidList (pmfOfReal D hD hs) k
  rw [listProb_eq_mass D hD hs, funext (optProb_mass ν), tvLe_iff_tvDist_le]
  have h' := tvLe_iidList (k := k) hD hs h
  rw [listProb_eq_mass D hD hs, tvLe_iff_tvDist_le] at h'
  exact (tvDist_map_le (iidList μ k) ν some).trans h'

end GDD.Prob
