import ExactCVP.ReleaseRectLaw

/-!
# Success in the original ambient space

The rank count is a count of integer coefficients of the rectangular
matrix. All choices of coordinates, shortest vectors, good primes and
multipliers in the lower bound are confined to the proof.
-/

noncomputable section
namespace CVPRelease.Rect

open GDD.Lattice GDD.External GDD.External.SD16 GDD.Prob
open CVP.FixedMoves CVP.Parameters
open LinftySVP.Algorithm (Program)

variable {m n : ℕ} (A : Spec.Basis m n) (S : Program) (T : Cost)

/-- Map the explicit padding failure to the same fallback as a bad reply. -/
def coefficients (H : ℕ) : PMF (Coeff n) :=
  (trial A S T H).map Mixture.orZero

/-- Ambient point distribution, for interpreting the sampled integer coordinates. -/
def points (H : ℕ) : PMF (Ambient m) :=
  (coefficients A S T H).map (point A)

theorem coefficients_prob (H : ℕ) (E₀ : Set (Coeff n)) (h0 : 0 ∉ E₀) :
    eventProb (coefficients A S T H) E₀ = eventProb (trial A S T H) (some '' E₀) := by
  rw [coefficients, eventProb_map]
  apply congrArg (eventProb _)
  ext o
  cases o with
  | none =>
    change (0 : Coeff n) ∈ E₀ ↔ none ∈ some '' E₀
    simp [h0]
  | some c => simp [Mixture.orZero]

theorem point_zero : point A 0 = 0 := by
  simpa only [sub_self] using point_sub A (0 : Coeff n) 0

/-- Every nonzero point event has identical probability with either convention. -/
theorem points_prob (H : ℕ) {x : Ambient m} (h0 : x ≠ 0) :
    (points A S T H x).toReal =
      eventProb (trial A S T H) (some '' {c | point A c = x}) := by
  rw [← eventProb_singleton, points, eventProb_map]
  apply coefficients_prob
  exact fun he => h0 ((show point A 0 = x from he).symm.trans (point_zero A))

variable {S : Program} {ρ : ℝ} (hS : Spec.ExactSVP S ρ)
  (hA : LinearIndependent ℚ A.col) {x : Ambient m}

include hA in
/-- The only service hypothesis is the public standalone specification.
The trial uses the same exponents and the same service for every eligible point. -/
theorem trial_point_rank (hx : x ∈ lattice A) (h0 : x ≠ 0)
    (H : ℕ) (hH : Mixture.coeffCount (point A) x ≤ 2 ^ H) :
    1 / (4718592 * ((H : ℝ) + 17) * (Range.binCount H : ℝ) ^ 2 *
      Mixture.coeffCount (point A) x) ≤
      eventProb (trial A S (cost hS) H) (some '' {c | point A c = x}) :=
  (sameNorm A hA).image_rank _ (kernel_forces A hS hA) hx h0 H hH

include hA in
/-- Rank guarantee for the actual integer output law with zero fallback. -/
theorem point_rank (hx : x ∈ lattice A) (h0 : x ≠ 0)
    (H : ℕ) (hH : Mixture.coeffCount (point A) x ≤ 2 ^ H) :
    1 / (4718592 * ((H : ℝ) + 17) * (Range.binCount H : ℝ) ^ 2 *
      Mixture.coeffCount (point A) x) ≤
      eventProb (coefficients A S (cost hS) H) {c | point A c = x} := by
  have hz : (0 : Coeff n) ∉ {c | point A c = x} :=
    fun he => h0 ((show point A 0 = x from he).symm.trans (point_zero A))
  rw [coefficients_prob A S _ _ _ hz]
  exact trial_point_rank A hS hA hx h0 H hH

include hA in
/-- Point mass in the original row space. There is no square rational witness. -/
theorem points_rank (hx : x ∈ lattice A) (h0 : x ≠ 0)
    (H : ℕ) (hH : Mixture.coeffCount (point A) x ≤ 2 ^ H) :
    1 / (4718592 * ((H : ℝ) + 17) * (Range.binCount H : ℝ) ^ 2 *
      Mixture.coeffCount (point A) x) ≤ (points A S (cost hS) H x).toReal := by
  rw [points_prob A S _ _ h0]
  exact trial_point_rank A hS hA hx h0 H hH

/-- A single pair of word widths suffices on the entire closed ball. -/
theorem trial_point_rank_packing {U ell : ℝ} (b : ℕ) (hell : 0 < ell)
    (hmin : ell ≤ firstMinimum (Isometry.basis A hA).points)
    (hb : 1 + 2 * U / ell ≤ (2 : ℝ) ^ b)
    (hx : x ∈ lattice A) (h0 : x ≠ 0) (hU : ‖x‖ ≤ U) :
    1 / (4718592 * (((n * b : ℕ) : ℝ) + 17) * (Range.binCount (n * b) : ℝ) ^ 2 *
      Mixture.coeffCount (point A) x) ≤
      eventProb (trial A S (cost hS) (n * b)) (some '' {c | point A c = x}) :=
  (sameNorm A hA).image_rank_packing _ (kernel_forces A hS hA) b hell hmin hb hx h0 hU

end CVPRelease.Rect
