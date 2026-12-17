module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! Real-valued masses and event probabilities for discrete laws. -/

public section

noncomputable section

namespace GDD.Prob

open scoped ENNReal

variable {α β ι : Type*}

/-- The probability of an arbitrary event under a discrete law, as a real number. -/
@[expose] def eventProb (μ : PMF α) (E : Set α) : ℝ := (μ.toOuterMeasure E).toReal

theorem summable_mass (μ : PMF α) : Summable fun x => (μ x).toReal :=
  ENNReal.summable_toReal μ.tsum_coe_ne_top

@[simp] theorem tsum_mass (μ : PMF α) : (∑' x, (μ x).toReal) = 1 := by
  rw [← ENNReal.tsum_toReal_eq μ.apply_ne_top, μ.tsum_coe, ENNReal.toReal_one]

theorem mass_le_one (μ : PMF α) (x : α) : (μ x).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (μ.coe_le_one x)

theorem summable_weighted (μ : PMF α) {f : α → ℝ} {c : ℝ}
    (h0 : ∀ x, 0 ≤ f x) (hc : ∀ x, f x ≤ c) :
    Summable fun x => (μ x).toReal * f x :=
  Summable.of_nonneg_of_le (fun x => mul_nonneg ENNReal.toReal_nonneg (h0 x))
    (fun x => mul_le_mul_of_nonneg_left (hc x) ENNReal.toReal_nonneg)
    ((summable_mass μ).mul_right c)

theorem tsum_weighted_le_of_support (μ : PMF α) {f : α → ℝ} {c : ℝ}
    (hf : Summable fun x => (μ x).toReal * f x) (hc : ∀ x ∈ μ.support, f x ≤ c) :
    (∑' x, (μ x).toReal * f x) ≤ c := by
  calc
    _ ≤ ∑' x, (μ x).toReal * c := hf.tsum_le_tsum (fun x => by
      by_cases hx : x ∈ μ.support
      · exact mul_le_mul_of_nonneg_left (hc x hx) ENNReal.toReal_nonneg
      · simp [(μ.apply_eq_zero_iff x).2 hx]) ((summable_mass μ).mul_right c)
    _ = c := by rw [tsum_mul_right, tsum_mass, one_mul]

theorem outerMeasure_le_one (μ : PMF α) (E : Set α) : μ.toOuterMeasure E ≤ 1 :=
  (μ.toOuterMeasure.mono (Set.subset_univ E)).trans_eq
    ((μ.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _))

theorem outerMeasure_ne_top (μ : PMF α) (E : Set α) : μ.toOuterMeasure E ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (outerMeasure_le_one μ E)

theorem eventProb_nonneg (μ : PMF α) (E : Set α) : 0 ≤ eventProb μ E :=
  ENNReal.toReal_nonneg

theorem eventProb_le_one (μ : PMF α) (E : Set α) : eventProb μ E ≤ 1 := by
  simpa [eventProb] using ENNReal.toReal_mono ENNReal.one_ne_top (outerMeasure_le_one μ E)

theorem eventProb_mono_support (μ : PMF α) {E F : Set α} (h : E ∩ μ.support ⊆ F) :
    eventProb μ E ≤ eventProb μ F :=
  ENNReal.toReal_mono (outerMeasure_ne_top μ F) (μ.toOuterMeasure_mono h)

theorem eventProb_mono (μ : PMF α) {E F : Set α} (h : E ⊆ F) :
    eventProb μ E ≤ eventProb μ F :=
  eventProb_mono_support μ (Set.inter_subset_left.trans h)

@[simp] theorem eventProb_empty (μ : PMF α) : eventProb μ ∅ = 0 := by
  simp [eventProb]

@[simp] theorem eventProb_singleton (μ : PMF α) (x : α) : eventProb μ {x} = (μ x).toReal := by
  rw [eventProb, μ.toOuterMeasure_apply_singleton]

theorem eventProb_compl (μ : PMF α) (E : Set α) : eventProb μ Eᶜ = 1 - eventProb μ E := by
  classical
  have h : μ.toOuterMeasure E + μ.toOuterMeasure Eᶜ = 1 := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add, ← μ.tsum_coe]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ E <;> simp [hx]
  have hreal := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (outerMeasure_ne_top μ E) (outerMeasure_ne_top μ Eᶜ),
    ENNReal.toReal_one] at hreal
  unfold eventProb
  linarith only [hreal]

theorem eventProb_eq_tsum (μ : PMF α) (E : Set α) :
    eventProb μ E = ∑' x, E.indicator (fun x => (μ x).toReal) x := by
  rw [eventProb, μ.toOuterMeasure_apply, ENNReal.tsum_toReal_eq (fun x =>
    ne_top_of_le_ne_top (μ.apply_ne_top x) (Set.indicator_apply_le fun _ => le_rfl))]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ E <;> simp [hx]

theorem eventProb_map (μ : PMF α) (f : α → β) (E : Set β) :
    eventProb (μ.map f) E = eventProb μ (f ⁻¹' E) := by
  rw [eventProb, PMF.toOuterMeasure_map_apply, eventProb]

theorem eventProb_bind (μ : PMF α) (K : α → PMF β) (E : Set β) :
    eventProb (μ.bind K) E = ∑' x, (μ x).toReal * eventProb (K x) E := by
  rw [eventProb, PMF.toOuterMeasure_bind_apply, ENNReal.tsum_toReal_eq (fun x =>
    ENNReal.mul_ne_top (μ.apply_ne_top x) (outerMeasure_ne_top (K x) E))]
  exact tsum_congr fun _ => ENNReal.toReal_mul

theorem bind_apply_toReal (μ : PMF α) (K : α → PMF β) (y : β) :
    ((μ.bind K) y).toReal = ∑' x, (μ x).toReal * (K x y).toReal := by
  simpa only [eventProb_singleton] using eventProb_bind μ K {y}

/-- The union bound for an arbitrary finite family of events. -/
theorem eventProb_biUnion_le (μ : PMF α) (s : Finset ι) (E : ι → Set α) :
    eventProb μ (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, eventProb μ (E i) := by
  unfold eventProb
  rw [← ENNReal.toReal_sum (fun i _ => outerMeasure_ne_top μ (E i))]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 (fun i _ => outerMeasure_ne_top μ (E i)))
    (MeasureTheory.measure_biUnion_finset_le (μ := μ.toOuterMeasure) s E)

theorem eventProb_iUnion_le [Fintype ι] (μ : PMF α) (E : ι → Set α) :
    eventProb μ (⋃ i, E i) ≤ ∑ i, eventProb μ (E i) := by
  simpa using eventProb_biUnion_le μ Finset.univ E

theorem eventProb_union_le (μ : PMF α) (E F : Set α) :
    eventProb μ (E ∪ F) ≤ eventProb μ E + eventProb μ F := by
  unfold eventProb
  rw [← ENNReal.toReal_add (outerMeasure_ne_top μ E) (outerMeasure_ne_top μ F)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨outerMeasure_ne_top μ E,
    outerMeasure_ne_top μ F⟩) (MeasureTheory.measure_union_le E F)

end GDD.Prob
