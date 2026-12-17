import ExactCVP.ReleaseLeaf
import ExactCVP.ReleaseDepth
import ExactCVP.ReleaseFront

/-! # The actual Gaussian leaf error at a common precision and its tree budget -/
noncomputable section
namespace CVPRelease.Accuracy
open CVP
open CVPRelease.Scalar (Tape)
open CVP.IntegerAveraging CVP.Parameters CVP.ParityMass
open GDD.Prob GDD.Sampling Filter
open scoped InnerProductSpace

def unit (n : ℕ) := ((2:ℝ)^(n^3))⁻¹
def error (n : ℕ) := 4*((n:ℝ)+1)*unit n

theorem aggregate :
    ∀ᶠ n : ℕ in atTop, ∀ m ≤ n, ∀ d : ℕ,
      (Front.arrivals m d (padding n) : ℝ) * error n ≤ 1/(2:ℝ)^padding n/16 := by
  filter_upwards [Depth.eventually_tv_le_count 4 1] with n hn m hm d
  simpa only [error, unit, pow_one, one_div, mul_assoc] using
    hn m hm d (Front.arrivals m d (padding n)) rfl

theorem scalar {d n : ℕ} {ε : ℝ} (hd : d ≤ n)
    (he : ε ≤ 2*(n:ℝ)*(1/2:ℝ)^(n^3)) :
    ε + (2:ℝ)^(-((n:ℝ)^3)) + 1/2^(n^3) + (d:ℝ)/2^(n^3) ≤ error n := by
  rw [← Nat.cast_pow, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  rw [one_div_pow, one_div] at he
  have d' : (d:ℝ) ≤ n := by exact_mod_cast hd
  rw [one_div, div_eq_mul_inv, error, unit]
  have pos : 0 < ((2:ℝ)^(n^3))⁻¹ := by positivity
  have small := mul_le_mul_of_nonneg_right d' pos.le
  have zero := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) pos.le
  linarith only [he,small,zero,pos]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P L : AddSubgroup E} {S : Submodule ℝ E} [DiscreteTopology P] [DiscreteTopology L]
    {m n N d a w : ℕ} (W : AddSubgroup L) (b : L ≃+ Vec m) (t : E) {s : ℝ}
    (chart : Chart.Data (W.map L.subtype) P S d)
    (R : LeafTV.ReverseLaw P (Fin d → ℤ))

/-- Equality of the complete table and accuracy on its conditional histories
suffice. A fresh bit slice first draws a suffix and then the reverse prefix.
Here n is the original rank, even at much smaller recursive dimensions. -/
theorem cubic (hs : 0 < s) (matchWeight : Chart.Matches W t chart R s)
    (hn : 4 ≤ n) (hr : Discrete.rank P ≤ n) (hd : d ≤ n)
    (distortion : R.ε ≤ 2*(n:ℝ)*(1/2:ℝ)^(n^3))
    {f : Fin N → P} {v : Fin N → ℚ} {Q : ℚ}
    (hN : 0 < N) (ha : N ≤ 2^a)
    (he : Suffix.Enumerates f (Projected.A P (-Sᗮ.starProjection t) s ((n:ℝ)^3)))
    (score : ∀ i, (v i:ℝ) = ‖-Sᗮ.starProjection t + (f i:E)‖^2)
    (sq : (Q:ℝ) = s^2) (fallback : Fin N)
    {width : Fin d → ℚ} (positive : ∀ i, 0 < width i)
    (sizes : ∀ i, ScalarBounds.ratBits (width i) ≤ w)
    (centers : P → Fin d → Reverse.State d → ℚ)
    (hist : ∀ y ∈ Projected.A P (-Sᗮ.starProjection t) s ((n:ℝ)^3),
      R.draw y = reversePMF 0 d (Reverse.idealKernel width (centers y) positive)) :
    let tab := Suffix.build v hN Q (a+n^3+3)
    let sample := Leaf.program tab fallback f w (n^3) width centers (Chart.lift W b chart)
    tvDist (Normal.mark W b t hs)
      ((Poisson.uniform (Tape (Leaf.bits tab d w (n^3)))).map sample) ≤ error n := by
  have hQ : 0 < Q := by exact_mod_cast (sq.symm ▸ (sq_pos_of_pos hs) : (0:ℝ) < Q)
  let c := Real.exp (Real.pi * offset P (-Sᗮ.starProjection t) / s^2)
  have hw (i : Fin N) : (Chart.weights P S t hs).w (f i) = c * Suffix.weight Q (v i) := by
    simp only [Chart.weights, Projected.w, energy_scale, RankGap.weight, Suffix.weight, sq, score, c]
  have tail := Projected.omitted_fraction_cubic P (-Sᗮ.starProjection t) hs hn hr
  intro tab sample
  rw [tvDist_comm]
  exact (Leaf.tv W b t chart R hs matchWeight hN he (Real.exp_pos _) hw hQ ha
    (show 1 ≤ n^3 by exact Nat.one_le_pow _ _ (by omega)) fallback tail positive sizes centers hist).trans
      (scalar hd distortion)

end CVPRelease.Accuracy
