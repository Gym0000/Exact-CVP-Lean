import ExactCVP.ReleaseActualTagsSplit
import CVP.AdaptiveSearch

/-!
# Fair input bits and the dense branch

The probability is taken on the original tape. Neither the minimizer nor
the intrinsic choice of representatives is used to generate the bits.
-/

noncomputable section
namespace CVPRelease.ActualTags

open Spec CVP CVP.ListCard CVP.ParityMass CVP.ParityMass.Discrete CVP.Parameters
open GDD.Prob
open scoped ENNReal

variable {p n : ℕ}

theorem bitLift_range (h : Coeff n) :
    h ∈ Set.range bitLift ↔ ∀ i, h i = 0 ∨ h i = 1 := by
  constructor
  · rintro ⟨w, rfl⟩
    exact bitLift_binary w
  · intro hb
    refine ⟨fun i => decide (h i = 1), ?_⟩
    funext i
    rcases hb i with hi | hi <;> simp [bitLift, hi]

/-- The full distribution of the integer coefficients, including off-support values. -/
theorem bitLift_mass (h : Coeff n) :
    (Draw.fairBits n).map bitLift h =
      if ∀ i, h i = 0 ∨ h i = 1 then ((2 : ℝ≥0∞) ^ n)⁻¹ else 0 := by
  split
  · next binary =>
    obtain ⟨w, rfl⟩ := (bitLift_range h).mpr binary
    rw [map_apply_of_injective _ bitLift_injective, Draw.fairBits_uniform, Draw.uniform_apply]
    simp
  · next other =>
    apply (PMF.apply_eq_zero_iff _ _).mpr
    intro mem
    obtain ⟨w, _, hw⟩ := (PMF.mem_support_map_iff ..).mp mem
    exact other ((bitLift_range h).mp ⟨w, hw⟩)

variable (B : Basis p n) (t : Fin p → ℚ) (m : groupOf B)
    {c : Schedule} {s tHot : ℝ}

/-- The dichotomy with exactly n independent bits and no rank casts in the budgets. -/
theorem tape_dichotomy (ind : LinearIndependent ℚ B.col) (large : Large c n)
    (hs : 0 < s) (ht : 0 < tHot) :
    ratio (groupOf B) (origin t) s ≤ (2 : ℝ) ^ (n - labels c n) ∨
    1 / (4 * (2 : ℝ) ^ labels c n) ≤ eventProb (Draw.fairBits n)
      {w | toTag B w ∈ light (groupOf B) (origin t) m
        (2 * ((labels c n : ℝ) * s ^ 2)) tHot (threshold n)} := by
  rw [tag_event B ind]
  have hr := input_rank B ind
  have hK : Large c (rank (groupOf B)) := by rwa [hr]
  simpa only [card_tags, hr] using Parameters.dichotomy (groupOf B) hK hs ht (origin t) m

/-- Increasing the allowed excess only enlarges the available set.
The mass tests on both half-shifts are unchanged. -/
theorem light_mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (K : AddSubgroup E) [DiscreteTopology K] (x : E) (z : K)
    {a b : ℝ} (hab : a ≤ b) (s r : ℝ) :
    light K x z a s r ⊆ light K x z b s r := by
  classical
  intro j hj
  obtain ⟨ha, tests⟩ := Finset.mem_filter.mp hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hi).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, ?_, rfl⟩, tests⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hk.trans (add_le_add_right hab _)⟩

/-- Actual probability of a light label in the dense branch. The exact
schedule allowance is included by taking equality in the tolerance bound. -/
theorem light_probability (ind : LinearIndependent ℚ B.col) (large : Large c n)
    (hs : 0 < s) (ht : 0 < tHot)
    (dense : (2 : ℝ) ^ (n - labels c n) < ratio (groupOf B) (origin t) s)
    {H : ℝ} (allowance : (labels c n : ℝ) * s ^ 2 ≤ H) :
    1 / (4 * (2 : ℝ) ^ labels c n) ≤ eventProb (Draw.fairBits n)
      {w | toTag B w ∈ light (groupOf B) (origin t) m (2 * H) tHot (threshold n)} := by
  have lower := (tape_dichotomy B t m ind large hs ht).resolve_left (not_le.mpr dense)
  refine lower.trans (eventProb_mono _ ?_)
  exact fun _ hw => light_mono _ _ _ (mul_le_mul_of_nonneg_left allowance (by norm_num)) _ _ hw

#print axioms bitLift_range
#print axioms bitLift_mass
#print axioms tape_dichotomy
#print axioms light_mono
#print axioms light_probability

end CVPRelease.ActualTags
