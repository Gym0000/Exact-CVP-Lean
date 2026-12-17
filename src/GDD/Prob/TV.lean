module

public import GDD.Prob.Basic

/-! Total variation on probability mass functions and its event characterization. -/

public section

noncomputable section

namespace GDD.Prob

variable {α β : Type*}

/-- Total variation is half the sum of the absolute differences of the atom masses. -/
def tvDist (μ ν : PMF α) : ℝ := (1 / 2) * ∑' x, |(μ x).toReal - (ν x).toReal|

theorem tvDist_def (μ ν : PMF α) :
    tvDist μ ν = (1 / 2) * ∑' x, |(μ x).toReal - (ν x).toReal| := by
  unfold tvDist
  rfl

theorem summable_tvDist (μ ν : PMF α) :
    Summable fun x => |(μ x).toReal - (ν x).toReal| := by
  refine Summable.of_nonneg_of_le (fun x => abs_nonneg _) (fun x => ?_)
    ((summable_mass μ).add (summable_mass ν))
  rw [abs_sub_le_iff]
  constructor <;> linarith [ENNReal.toReal_nonneg (a := μ x), ENNReal.toReal_nonneg (a := ν x)]

theorem tvDist_nonneg (μ ν : PMF α) : 0 ≤ tvDist μ ν := by
  unfold tvDist
  exact mul_nonneg (by norm_num) (tsum_nonneg fun _ => abs_nonneg _)

@[simp] theorem tvDist_self (μ : PMF α) : tvDist μ μ = 0 := by
  simp [tvDist]

theorem tvDist_comm (μ ν : PMF α) : tvDist μ ν = tvDist ν μ := by
  unfold tvDist
  exact congrArg _ (tsum_congr fun _ => abs_sub_comm _ _)

theorem tvDist_triangle (μ ν ξ : PMF α) : tvDist μ ξ ≤ tvDist μ ν + tvDist ν ξ := by
  have h := (summable_tvDist μ ξ).tsum_le_tsum (fun x => abs_sub_le
    (μ x).toReal (ν x).toReal (ξ x).toReal) ((summable_tvDist μ ν).add (summable_tvDist ν ξ))
  rw [(summable_tvDist μ ν).tsum_add (summable_tvDist ν ξ)] at h
  unfold tvDist
  linarith

theorem summable_posDiff (μ ν : PMF α) :
    Summable fun x => max ((μ x).toReal - (ν x).toReal) 0 :=
  Summable.of_nonneg_of_le (fun _ => le_max_right _ _)
    (fun _ => max_le (sub_le_self _ ENNReal.toReal_nonneg) ENNReal.toReal_nonneg) (summable_mass μ)

/-- The total signed difference is zero, so the sum of positive differences gives TV. -/
theorem tvDist_eq_tsum_posDiff (μ ν : PMF α) :
    tvDist μ ν = ∑' x, max ((μ x).toReal - (ν x).toReal) 0 := by
  have habs (d : ℝ) : |d| = 2 * max d 0 - d := by
    rcases le_total 0 d with hd | hd
    · rw [abs_of_nonneg hd, max_eq_left hd]; ring
    · rw [abs_of_nonpos hd, max_eq_right hd]; ring
  simp_rw [tvDist, habs]
  rw [((summable_posDiff μ ν).mul_left 2).tsum_sub ((summable_mass μ).sub (summable_mass ν)),
    (summable_mass μ).tsum_sub (summable_mass ν), tsum_mass, tsum_mass, tsum_mul_left]
  ring

theorem tvDist_le_one (μ ν : PMF α) : tvDist μ ν ≤ 1 := by
  rw [tvDist_eq_tsum_posDiff, ← tsum_mass μ]
  exact (summable_posDiff μ ν).tsum_le_tsum
    (fun _ => max_le (sub_le_self _ ENNReal.toReal_nonneg) ENNReal.toReal_nonneg) (summable_mass μ)

/-- A function taking values in `[0, 1]` tests the signed difference of two laws. -/
theorem tsum_weighted_sub_le_tvDist (μ ν : PMF α) {f : α → ℝ}
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    (∑' x, (μ x).toReal * f x) - (∑' x, (ν x).toReal * f x) ≤ tvDist μ ν := by
  rw [← (summable_weighted μ h0 h1).tsum_sub (summable_weighted ν h0 h1), tvDist_eq_tsum_posDiff]
  refine ((summable_weighted μ h0 h1).sub (summable_weighted ν h0 h1)).tsum_le_tsum
    (fun x => ?_) (summable_posDiff μ ν)
  rw [← sub_mul]
  calc
    _ ≤ max ((μ x).toReal - (ν x).toReal) 0 * f x :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (h0 x)
    _ ≤ _ := mul_le_of_le_one_right (le_max_right _ _) (h1 x)

theorem eventProb_eq_tsum_weighted (μ : PMF α) (E : Set α) :
    eventProb μ E = ∑' x, (μ x).toReal * E.indicator (fun _ => (1 : ℝ)) x := by
  rw [eventProb_eq_tsum]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ E <;> simp [hx]

theorem eventProb_sub_le_tvDist (μ ν : PMF α) (E : Set α) :
    eventProb μ E - eventProb ν E ≤ tvDist μ ν := by
  rw [eventProb_eq_tsum_weighted, eventProb_eq_tsum_weighted]
  exact tsum_weighted_sub_le_tvDist μ ν (Set.indicator_nonneg fun _ _ => zero_le_one)
    (fun _ => Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one))

theorem abs_sub_eventProb_le_tvDist (μ ν : PMF α) (E : Set α) :
    |eventProb μ E - eventProb ν E| ≤ tvDist μ ν := by
  rw [abs_sub_le_iff]
  exact ⟨eventProb_sub_le_tvDist μ ν E, tvDist_comm ν μ ▸ eventProb_sub_le_tvDist ν μ E⟩

/-- The event containing the atoms where `μ` dominates `ν` attains TV. -/
theorem eventProb_sub_eq_tvDist (μ ν : PMF α) :
    let E := {x | (ν x).toReal ≤ (μ x).toReal}
    eventProb μ E - eventProb ν E = tvDist μ ν := by
  classical
  let E := {x | (ν x).toReal ≤ (μ x).toReal}
  change eventProb μ E - eventProb ν E = _
  have hs (P : PMF α) : Summable (E.indicator fun x => (P x).toReal) :=
    (summable_mass P).indicator E
  rw [eventProb_eq_tsum, eventProb_eq_tsum, ← (hs μ).tsum_sub (hs ν), tvDist_eq_tsum_posDiff]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ E
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, max_eq_left (sub_nonneg.mpr hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, sub_self,
      max_eq_right (sub_nonpos.mpr (le_of_not_ge hx))]

theorem tvDist_le_iff_eventProb_sub_le (μ ν : PMF α) (ε : ℝ) :
    tvDist μ ν ≤ ε ↔ ∀ E, eventProb μ E - eventProb ν E ≤ ε := by
  refine ⟨fun h E => (eventProb_sub_le_tvDist μ ν E).trans h, fun h => ?_⟩
  rw [← eventProb_sub_eq_tvDist μ ν]
  exact h _

theorem tvDist_eq_iSup (μ ν : PMF α) :
    tvDist μ ν = ⨆ E : Set α, |eventProb μ E - eventProb ν E| := by
  have hb : BddAbove (Set.range fun E => |eventProb μ E - eventProb ν E|) :=
    ⟨tvDist μ ν, Set.forall_mem_range.mpr (abs_sub_eventProb_le_tvDist μ ν)⟩
  refine le_antisymm ?_ (ciSup_le (abs_sub_eventProb_le_tvDist μ ν))
  have h := eventProb_sub_eq_tvDist μ ν
  convert le_ciSup hb {x | (ν x).toReal ≤ (μ x).toReal} using 1
  rw [h, abs_of_nonneg (tvDist_nonneg μ ν)]

/-- Mapping a discrete law through a deterministic function contracts TV. -/
theorem tvDist_map_le (μ ν : PMF α) (f : α → β) :
    tvDist (μ.map f) (ν.map f) ≤ tvDist μ ν := by
  refine (tvDist_le_iff_eventProb_sub_le _ _ _).2 fun E => ?_
  rw [eventProb_map, eventProb_map]
  exact eventProb_sub_le_tvDist μ ν _

/-- The TV distance of two outputs on one probability space is at most their disagreement. -/
theorem tvDist_map_map_le (ω : PMF α) (f g : α → β) :
    tvDist (ω.map f) (ω.map g) ≤ eventProb ω {x | f x ≠ g x} := by
  refine (tvDist_le_iff_eventProb_sub_le _ _ _).2 fun E => ?_
  rw [eventProb_map, eventProb_map, sub_le_iff_le_add, add_comm]
  refine (eventProb_mono ω (F := g ⁻¹' E ∪ {x | f x ≠ g x}) ?_).trans (eventProb_union_le _ _ _)
  intro x hx
  by_cases h : f x = g x
  · exact Or.inl (show g x ∈ E from h ▸ hx)
  · exact Or.inr h

/-- A joint PMF bounds the distance of its two marginals by the off-diagonal mass. -/
theorem tvDist_le_of_coupling (μ ν : PMF α) (J : PMF (α × α))
    (hμ : J.map Prod.fst = μ) (hν : J.map Prod.snd = ν) :
    tvDist μ ν ≤ eventProb J {p | p.1 ≠ p.2} := by
  rw [← hμ, ← hν]
  exact tvDist_map_map_le J Prod.fst Prod.snd

end GDD.Prob
