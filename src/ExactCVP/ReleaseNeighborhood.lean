import CVP.NetMass
import CVP.ParityMassDiscrete
import ExactCVP.ReleaseNeighborhoodTargets

/-!
# Tree root neighborhood lower bounds

Write R = 2^d and W_t for the centered mass at width t. The displacement
estimate `neighborhood_lower` uses the closed cutoff 19d/3. Here we apply
its injective reindexing to the actual target set and normalize by M W_s.
The projected case uses a singleton and needs no doubling bound.
-/

noncomputable section
namespace CVPRelease.Neighborhood

open CVP CVP.RankGap CVP.ParityMass CVP.GaussianMass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : AddSubgroup E) {s M : ℝ} {d ω : ℕ}

/-- For a projection the entire target set consists of one point.
An excess of at most one bit gives energy between one half and one. -/
theorem projection_singleton (hs : 0 < s) (x : E) (m : L)
    (hy : excess (offset L x) s (x + m) ≤ 1) :
    targets L (x + m) s 0 = {x + (m : E)} ∧
      1 / 2 ≤ targetMass L x m s 0 ∧ targetMass L x m s 0 ≤ 1 := by
  rw [targetMass_zero L hs]
  refine ⟨targets_zero L hs _, ?_, energy_le_one (offset_le L x m) s⟩
  simpa only [pow_one] using
    energy_lower (d := 1) (D := offset L x) (s := s) (y := x + m) (by simpa using hy)

variable [FiniteDimensional ℝ E] [DiscreteTopology L]

/-- The lower bound on distinct points of x + L in the target parity class. -/
theorem targetMass_lower (hs : 0 < s) (hd : 1 ≤ d)
    (hr : mass (L : Set E) s / mass (L : Set E) (s / 2) ≤ ((2 : ℝ)^d)^17)
    (x : E) (m : L) (hy : excess (offset L x) s (x + m) ≤ d) :
    mass (L : Set E) (s / 2) / (4 * (2 : ℝ)^d) ≤ targetMass L x m s d := by
  rw [targetMass_eq_moves]
  exact neighborhood_lower L hs hd hr x m hy

/-- Normalize the actual target mass by the full-width centered mass.
Both centered normalizers are positive by discrete Gaussian convergence. -/
theorem quantitative (hs : 0 < s) (hd : 1 ≤ d) (hM : 0 < M)
    (hr : mass (L : Set E) s / mass (L : Set E) (s / 2) ≤ ((2 : ℝ)^d)^17)
    (x : E) (m : L) (hy : excess (offset L x) s (x + m) ≤ d) :
    (2 : ℝ)^d / (4 * M) ≤
      (((2 : ℝ)^d)^19 / (M * mass (L : Set E) s)) * targetMass L x m s d := by
  have hw := mass_pos (finite_mass L hs)
  have hn := mass_pos (finite_mass L (half_pos hs))
  have lower : mass (L : Set E) s / ((2 : ℝ)^d)^17 ≤ mass (L : Set E) (s / 2) := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact (div_le_iff₀ hn).mp hr
  calc
    _ = (((2 : ℝ)^d)^19 / (M * mass (L : Set E) s)) *
        (mass (L : Set E) s / ((2 : ℝ)^d)^17 / (4 * (2 : ℝ)^d)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right lower (by positivity)).trans
        (targetMass_lower L hs hd hr x m hy)) (by positivity)

/-- The same estimate using the logarithmic width condition from the net. -/
theorem quantitative_of_logRatio (hs : 0 < s) (hd : 1 ≤ d) (hM : 0 < M)
    (hg : logRatio L s ≤ 17 * d)
    (x : E) (m : L) (hy : excess (offset L x) s (x + m) ≤ d) :
    (2 : ℝ)^d / (4 * M) ≤
      (((2 : ℝ)^d)^19 / (M * mass (L : Set E) s)) * targetMass L x m s d := by
  refine quantitative L hs hd hM ?_ x m hy
  rw [div_le_iff₀ (mass_pos (finite_mass L (half_pos hs))), ← pow_mul, Nat.mul_comm d]
  exact NetMass.half L hs le_rfl hg

/-- At d = 0 the singleton alone supplies normalized mass at least 2^(-ω). -/
theorem projection_lower (hs : 0 < s) (hM : 0 < M)
    (budget : 2 * M * mass (L : Set E) s ≤ (2 : ℝ)^ω)
    (x : E) (m : L) (hy : excess (offset L x) s (x + m) ≤ 1) :
    1 / (2 : ℝ)^ω ≤ (1 / (M * mass (L : Set E) s)) * targetMass L x m s 0 := by
  have hw := mass_pos (finite_mass L hs)
  calc
    _ ≤ 1 / (2 * M * mass (L : Set E) s) := one_div_le_one_div_of_le (by positivity) budget
    _ = (1 / (M * mass (L : Set E) s)) * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (projection_singleton L hs x m hy).2.1 (by positivity)

/-- Equivalently, the projected repetition budget yields at least one unit. -/
theorem projection_scaled (hs : 0 < s) (hM : 0 < M)
    (budget : 2 * M * mass (L : Set E) s ≤ (2 : ℝ)^ω)
    (x : E) (m : L) (hy : excess (offset L x) s (x + m) ≤ 1) :
    1 ≤ ((2 : ℝ)^ω / (M * mass (L : Set E) s)) * targetMass L x m s 0 := by
  have h := (div_le_iff₀ (by positivity : 0 < (2 : ℝ)^ω)).mp
    (projection_lower L hs hM budget x m hy)
  exact h.trans_eq (by ring)

end CVPRelease.Neighborhood
