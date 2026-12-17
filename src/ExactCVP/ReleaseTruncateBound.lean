import ExactCVP.ReleaseTruncateKernel

/-!
# A conditional success bound with correlated charges

Each discarded draw consumes at least `16 * B + 1` units of the total
charge. In particular the counting argument works at budget zero too.
-/

namespace CVPRelease.Truncate

open Finset
open scoped Classical ENNReal

variable {Ω α : Type*} [Fintype Ω] {B : ℕ} {cost : Ω → ℕ} {win : Ω → Prop}

/-- Exactly the two aggregate facts needed about the outer draw. -/
structure Accounting (B : ℕ) (cost : Ω → ℕ) (win : Ω → Prop) : Prop where
  half : Fintype.card Ω ≤ 2 * #(univ.filter win)
  total : ∑ ω, cost ω ≤ Fintype.card Ω * B

/-- Charge all expensive draws, regardless of whether they cover. -/
theorem timeout_count (total : ∑ ω, cost ω ≤ Fintype.card Ω * B) :
    16 * #(univ.filter fun ω => 16 * B < cost ω) ≤ Fintype.card Ω := by
  let expensive := univ.filter fun ω => 16 * B < cost ω
  have pay : #expensive * (16 * B + 1) ≤ Fintype.card Ω * B := by
    calc
      _ = ∑ _ω ∈ expensive, (16 * B + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ ω ∈ expensive, cost ω := sum_le_sum fun _ h => (mem_filter.mp h).2
      _ ≤ ∑ ω, cost ω := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => Nat.zero_le _)
      _ ≤ _ := total
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos (16 * B))
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left 16 pay).trans (by
    rw [mul_left_comm 16 (Fintype.card Ω)]
    exact Nat.mul_le_mul_left _ (Nat.le_succ _))

/-- Even if every expensive draw covers, at least seven sixteenths of all
draws cover and stay within the cutoff. -/
theorem Accounting.retained_count (h : Accounting B cost win) :
    7 * Fintype.card Ω ≤ 16 * #(univ.filter fun ω => win ω ∧ cost ω ≤ 16 * B) := by
  have sub : univ.filter win ⊆
      univ.filter (fun ω => win ω ∧ cost ω ≤ 16 * B) ∪
        univ.filter (fun ω => 16 * B < cost ω) := by
    intro ω hω
    rcases le_or_gt (cost ω) (16 * B) with le | gt
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hω).2, le⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, gt⟩)
  have union := (card_le_card sub).trans (card_union_le _ _)
  have half := h.half
  have few := timeout_count h.total
  omega

variable [Nonempty Ω] (attempt : Ω → PMF α) (good : Ω → Set α)

/-- The probability of the explicit timeout atom, without conditioning
on any success or coverage event. -/
theorem timeout_mass :
    (cut B cost attempt none).toReal =
      (#(univ.filter fun ω => 16 * B < cost ω) : ℝ) / Fintype.card Ω := by
  rw [← PMF.toOuterMeasure_apply_singleton, cut, uniform_average]
  have each (ω : Ω) : ((branch B cost attempt ω).toOuterMeasure {none}).toReal =
      if 16 * B < cost ω then (1 : ℝ) else 0 := by
    by_cases h : 16 * B < cost ω
    · simp [branch, gate, h]
    · have empty : (fun a : α => some (ω, a)) ⁻¹' {none} = ∅ := by
        ext a
        simp
      rw [branch, gate, ite_eq_right h, PMF.toOuterMeasure_map_apply, empty]
      simp [h]
  simp_rw [each]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem timeout_le (total : ∑ ω, cost ω ≤ Fintype.card Ω * B) :
    (cut B cost attempt none).toReal ≤ 1 / 16 := by
  have few : 16 * (#(univ.filter fun ω => 16 * B < cost ω) : ℝ) ≤ Fintype.card Ω :=
    by exact_mod_cast timeout_count total
  rw [timeout_mass, div_le_iff₀ (by positivity)]
  linarith only [few]

/-- Only the retained covering draws need a conditional lower bound.
Neither the event nor the trial law has to be constant on these draws. -/
theorem Accounting.success (h : Accounting B cost win) {q : ℝ} (hq : 0 ≤ q)
    (trial : ∀ ω, win ω → cost ω ≤ 16 * B → q ≤ ((attempt ω).toOuterMeasure (good ω)).toReal) :
    7 / 16 * q ≤ ((cut B cost attempt).toOuterMeasure (hits good)).toReal := by
  let kept := univ.filter fun ω => win ω ∧ cost ω ≤ 16 * B
  have count : 7 * (Fintype.card Ω : ℝ) ≤ 16 * (#kept : ℝ) := by
    exact_mod_cast h.retained_count
  let mass := fun ω => if 16 * B < cost ω then 0 else ((attempt ω).toOuterMeasure (good ω)).toReal
  rw [cut_average, le_div_iff₀ (by positivity)]
  calc
    _ ≤ (#kept : ℝ) * q := by linarith only [mul_le_mul_of_nonneg_right count hq]
    _ = ∑ _ω ∈ kept, q := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ ω ∈ kept, mass ω := by
      refine sum_le_sum fun ω hω => ?_
      obtain ⟨hw, hc⟩ := (mem_filter.mp hω).2
      rw [show mass ω = _ from ite_eq_right (not_lt.mpr hc)]
      exact trial ω hw hc
    _ ≤ ∑ ω, mass ω := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ => ?_
      unfold mass
      split
      · exact le_rfl
      · exact ENNReal.toReal_nonneg

/-- In particular the signed trial's actual two-thirds guarantee suffices. -/
theorem Accounting.two_thirds (h : Accounting B cost win)
    (trial : ∀ ω, win ω → 2 / 3 ≤ ((attempt ω).toOuterMeasure (good ω)).toReal) :
    7 / 24 ≤ ((cut B cost attempt).toOuterMeasure (hits good)).toReal := by
  exact le_trans (by norm_num : (7 : ℝ) / 24 ≤ 7 / 16 * (2 / 3))
    (h.success attempt good (by norm_num) fun ω hw _ => trial ω hw)

/-- The quarter bound and an all-path work bound for the very same PMF. -/
theorem Accounting.quarter (h : Accounting B cost win)
    (trial : ∀ ω, win ω → 2 / 3 ≤ ((attempt ω).toOuterMeasure (good ω)).toReal)
    (work : Ω → α → ℕ) (bound : ∀ ω, ∀ a ∈ (attempt ω).support, work ω a ≤ cost ω) :
    1 / 4 ≤ ((cut B cost attempt).toOuterMeasure (hits good)).toReal ∧
      ∀ ω a, some (ω, a) ∈ (cut B cost attempt).support → work ω a ≤ 16 * B :=
  ⟨le_trans (by norm_num : (1 : ℝ) / 4 ≤ 7 / 24) (h.two_thirds attempt good trial),
    retained_bound B cost attempt work bound⟩

/-- The same implication directly in the probability type used by the release spec. -/
theorem Accounting.quarter_ennreal (h : Accounting B cost win)
    (trial : ∀ ω, win ω → (2 : ℝ≥0∞) / 3 ≤ (attempt ω).toOuterMeasure (good ω)) :
    (1 : ℝ≥0∞) / 4 ≤ (cut B cost attempt).toOuterMeasure (hits good) := by
  rw [← ENNReal.toReal_le_toReal (by finiteness) (event_ne_top _ _),
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  refine le_trans (by norm_num : (1 : ℝ) / 4 ≤ 7 / 24) (h.two_thirds attempt good ?_)
  intro ω hw
  simpa only [ENNReal.toReal_div, ENNReal.toReal_ofNat] using
    ENNReal.toReal_mono (event_ne_top _ _) (trial ω hw)

#print axioms Accounting
#print axioms timeout_count
#print axioms Accounting.retained_count
#print axioms timeout_mass
#print axioms timeout_le
#print axioms Accounting.success
#print axioms Accounting.two_thirds
#print axioms Accounting.quarter
#print axioms Accounting.quarter_ennreal

end CVPRelease.Truncate
