import ExactCVP.ReleaseGPVChartCore

/-!
# The GPV reverse law in the actual chart

The only possible nonpositive width occurs in rank zero. In that case
the GPV scan has no steps. A positive auxiliary width lets us use the
same constructor even there, and all fields are identified at the
original width.
-/

noncomputable section

namespace CVPRelease.GPVChart

open CVP.RankGap GDD.Sampling GDD.Gaussian
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K P : AddSubgroup E} {S : Submodule ℝ E} {d n₀ : ℕ}
    (a : Chart.Data K P S d) (I : S ≃ₗᵢ[ℝ] GDD.Lattice.E d)
    (B : GDD.Lattice.Basis d) (t : E) {s : ℝ}
    (hn : 4 ≤ n₀) (hd : d ≤ n₀) (hwide : gsMax B * (n₀ : ℝ) ^ 2 ≤ s)

private def scanWidth (s : ℝ) : ℝ := if 0 < s then s else 1

private theorem scanWidth_pos (s : ℝ) : 0 < scanWidth s := by
  unfold scanWidth
  split <;> first | assumption | exact one_pos

private theorem le_scanWidth (s : ℝ) : s ≤ scanWidth s := by
  unfold scanWidth
  split
  · exact le_rfl
  · exact (le_of_not_gt ‹¬0 < s›).trans zero_le_one

/-- The chart's GPV sampler. Compatibility is used to interpret the mass,
while the scan itself needs only the isometry, basis and width bound. -/
def reverseLaw : LeafTV.ReverseLaw P (Fin d → ℤ) :=
  LeafTV.gpvLaw B (scanWidth_pos s) (shift a I t) (epsilon n₀)
    (epsilon_nonneg n₀) (epsilon_le_quarter hn)
    (fun p => normalizer_bounds B hn hd (hwide.trans (le_scanWidth s)) (shift a I t p))

include hn hd hwide

/-- At positive width the entire law is the prescribed GPV law at `s`. -/
theorem reverseLaw_eq_gpvLaw (hs : 0 < s) :
    reverseLaw a I B t hn hd hwide =
      LeafTV.gpvLaw B hs (shift a I t) (epsilon n₀) (epsilon_nonneg n₀) (epsilon_le_quarter hn)
        (fun p => normalizer_bounds B hn hd hwide (shift a I t p)) := by
  have he (r : ℝ) (hr : 0 < r) (hw : gsMax B * (n₀ : ℝ) ^ 2 ≤ r) (hrs : r = s) :
      LeafTV.gpvLaw B hr (shift a I t) (epsilon n₀) (epsilon_nonneg n₀) (epsilon_le_quarter hn)
        (fun p => normalizer_bounds B hn hd hw (shift a I t p)) =
      LeafTV.gpvLaw B hs (shift a I t) (epsilon n₀) (epsilon_nonneg n₀) (epsilon_le_quarter hn)
        (fun p => normalizer_bounds B hn hd hwide (shift a I t p)) := by
    subst r
    rfl
  exact he _ (scanWidth_pos s) (hwide.trans (le_scanWidth s)) (ite_eq_left hs)

/-- For positive width this is exactly the local port’s GPV coordinate draw. -/
theorem reverseLaw_draw (hs : 0 < s) (p : P) :
    (reverseLaw a I B t hn hd hwide).draw p = gpvCoordinates B hs (shift a I t p) := by
  rw [reverseLaw_eq_gpvLaw a I B t hn hd hwide hs]
  rfl

/-- The reverse kernel reads the original width on every existing index.
This statement covers the empty scan even when the width is zero. -/
theorem reverseLaw_draw_reversePMF (p : P) :
    (reverseLaw a I B t hn hd hwide).draw p = reversePMF 0 d (fun i z =>
      scalarPMF (gsWidth_pos B (width_pos_of_index B hn hwide i) i)
        (gsCenter B (shift a I t p) i z)) := by
  change gpvCoordinates B (scanWidth_pos s) _ = _
  rw [gpvCoordinates_eq]
  apply congrArg (reversePMF 0 d)
  funext i z
  apply PMF.ext
  intro k
  rw [scalarPMF_apply, scalarPMF_apply, scanWidth, ite_eq_left (width_pos_of_index B hn hwide i)]

theorem reverseLaw_epsilon : (reverseLaw a I B t hn hd hwide).ε = epsilon n₀ := rfl

theorem reverseLaw_G (p : P) (z : Fin d → ℤ) :
    (reverseLaw a I B t hn hd hwide).G p z = gpvNormalizer B s (shift a I t p) z := by
  change gpvNormalizer B (scanWidth s) _ _ = _
  rw [gpvNormalizer_eq, gpvNormalizer_eq]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [scanWidth, ite_eq_left (width_pos_of_index B hn hwide i)]

theorem reverseLaw_D :
    (reverseLaw a I B t hn hd hwide).D = volumeFactor B.points s := by
  change volumeFactor B.points (scanWidth s) = _
  rw [← prod_gsWidth_eq_volumeFactor, ← prod_gsWidth_eq_volumeFactor]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [scanWidth, ite_eq_left (width_pos_of_index B hn hwide i)]

theorem reverseLaw_rho (p : P) (z : Fin d → ℤ) :
    (reverseLaw a I B t hn hd hwide).f p z = rho s (shift a I t p + B.point z) := by
  change rho (scanWidth s) _ = _
  by_cases hs : 0 < s
  · rw [scanWidth, ite_eq_left hs]
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos fun hd' =>
      hs (width_pos_of_index B hn hwide ⟨0, hd'⟩)
    subst d
    rw [Subsingleton.elim (shift a I t p + B.point z) 0, rho_zero, rho_zero]

/-- The numerator lives in the original ambient space, with no fiber normalization. -/
theorem reverseLaw_f (h : Compatible a I B) (p : P) (z : Fin d → ℤ) :
    (reverseLaw a I B t hn hd hwide).f p z =
      weight s (S.starProjection ((a.representative p : E) - t) + (a.directions z : E)) := by
  rw [reverseLaw_rho, rho_shift_add_point a I B h]

/-- Real atom probabilities with the actual history-dependent scalar product. -/
theorem reverseLaw_mass (h : Compatible a I B) (p : P) (z : Fin d → ℤ) :
    ((reverseLaw a I B t hn hd hwide).draw p z).toReal =
      weight s (S.starProjection ((a.representative p : E) - t) + (a.directions z : E)) /
        gpvNormalizer B s (shift a I t p) z := by
  rw [LeafTV.ReverseLaw.mass, reverseLaw_f a I B t hn hd hwide h, reverseLaw_G]

/-- Summing over the chart's coordinates gives the actual shifted slice mass. -/
theorem reverseLaw_fiberTotal (h : Compatible a I B) (p : P) :
    (reverseLaw a I B t hn hd hwide).fiberTotal p =
      shifted (slice K S) s (S.starProjection ((a.representative p : E) - t)) := by
  rw [LeafTV.ReverseLaw.fiberTotal, shifted, ← a.directions.toEquiv.tsum_eq]
  exact tsum_congr (reverseLaw_f a I B t hn hd hwide h p)

/-- Each true fiber sum lies in the same interval, even though the sums can differ. -/
theorem shifted_slice_bounds (h : Compatible a I B) (p : P) :
    volumeFactor B.points s * (1 - epsilon n₀) ≤
        shifted (slice K S) s (S.starProjection ((a.representative p : E) - t)) ∧
      shifted (slice K S) s (S.starProjection ((a.representative p : E) - t)) ≤
        volumeFactor B.points s * (1 + epsilon n₀) := by
  have hb := (reverseLaw a I B t hn hd hwide).fiber_bounds p
  rwa [reverseLaw_D, reverseLaw_epsilon, reverseLaw_fiberTotal a I B t hn hd hwide h] at hb

end CVPRelease.GPVChart
