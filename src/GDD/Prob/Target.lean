module

public import GDD.Prob.TV
public import GDD.Spec.DGS

/-! Bridges between discrete laws and the real targets in the DGS specifications. -/

public section

noncomputable section

namespace GDD.Prob

variable {α β : Type*}

/-- A real-valued nonnegative mass function summing to one defines a PMF. -/
def pmfOfReal (D : α → ℝ) (hD : ∀ x, 0 ≤ D x) (hs : HasSum D 1) : PMF α :=
  ⟨fun x => ENNReal.ofReal (D x), CompleteLattice.summable.hasSum_iff.2 (by
    rw [← ENNReal.ofReal_tsum_of_nonneg hD hs.summable, hs.tsum_eq, ENNReal.ofReal_one])⟩

@[simp] theorem pmfOfReal_apply_toReal (D : α → ℝ) (hD : ∀ x, 0 ≤ D x) (hs : HasSum D 1)
    (x : α) : (pmfOfReal D hD hs x).toReal = D x := by
  unfold pmfOfReal
  exact ENNReal.toReal_ofReal (hD x)

theorem tvLe_iff_tvDist_le (μ ν : PMF α) (ε : ℝ) :
    Spec.TVLe μ (fun x => (ν x).toReal) ε ↔ tvDist μ ν ≤ ε := by
  rw [Spec.TVLe, tvDist_def, and_iff_right (summable_tvDist μ ν)]

theorem tvLe_iff_tvDist_pmfOfReal_le (μ : PMF α) (D : α → ℝ) (hD : ∀ x, 0 ≤ D x)
    (hs : HasSum D 1) (ε : ℝ) : Spec.TVLe μ D ε ↔ tvDist μ (pmfOfReal D hD hs) ≤ ε := by
  rw [← tvLe_iff_tvDist_le]
  simp only [pmfOfReal_apply_toReal]

theorem map_apply_of_injective (μ : PMF α) {f : α → β} (hf : Function.Injective f) (x : α) :
    (μ.map f) (f x) = μ x := by
  classical
  rw [PMF.map_apply, tsum_eq_single x]
  · simp
  · intro y hy
    exact ite_eq_right (fun h => hy (hf h).symm)

theorem optProb_mass (μ : PMF α) (x : Option α) :
    Spec.optProb (fun x => (μ x).toReal) x = ((μ.map some) x).toReal := by
  cases x with
  | none => rw [Spec.optProb, PMF.map_apply]; simp
  | some x => rw [Spec.optProb, map_apply_of_injective μ (Option.some_injective α)]

/-- A bound to a probability target on successful outputs lifts to the `Option` output type. -/
theorem tvLe_map_some {μ : PMF α} {D : α → ℝ} {ε : ℝ} (hD : ∀ x, 0 ≤ D x)
    (hs : HasSum D 1) (h : Spec.TVLe μ D ε) : Spec.TVLe (μ.map some) (Spec.optProb D) ε := by
  let ν := pmfOfReal D hD hs
  have hν : (fun x => (ν x).toReal) = D := funext (pmfOfReal_apply_toReal D hD hs)
  rw [← hν]
  have heq := funext (optProb_mass ν)
  rw [heq, tvLe_iff_tvDist_le]
  exact (tvDist_map_le μ ν some).trans ((tvLe_iff_tvDist_pmfOfReal_le μ D hD hs ε).1 h)

end GDD.Prob
