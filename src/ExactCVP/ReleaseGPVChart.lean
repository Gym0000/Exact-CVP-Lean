import ExactCVP.ReleaseChart
import ExactCVP.ReleaseTheta
import ExactCVP.ReleaseLeafTV
import ExactCVP.ReleaseGPVChartLaw
import ExactCVP.ReleaseGPVChartGS

/-!
# GPV sampling on a chart of prefix directions

* `rho_shift_add_point` and `reverseLaw` consume a prescribed isometric
  frame and GDD matrix. `normalizer_bounds` is uniform in the shift and
  the reverse history.
* `isometry`, `basis`, `basis_compatible` and `gsVector_ambient` construct
  and verify the Euclidean data using the chart's integer coordinates.
* `chartLaw` requires only the spanning and dimension equalities and the
  width inequalities in the original metric. Its scalar kernel, Gaussian
  numerator, normalizer and common scale are expressed below in that metric.
* `ideal_map_split` identifies the globally normalized target on a discrete
  group, and `tvDist_chartLaw_le` compares it to the two-stage draw.

All dimensions may be zero except the external error parameter `n₀ ≥ 4`.
-/

noncomputable section

namespace CVPRelease.GPVChart

open CVP.RankGap GDD.Sampling InnerProductSpace
open scoped InnerProductSpace NNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K P : AddSubgroup E} {S : Submodule ℝ E} {d n₀ m : ℕ}
    (a : Chart.Data K P S d) (I : S ≃ₗᵢ[ℝ] GDD.Lattice.E d)
    (B : GDD.Lattice.Basis d)

/-- A uniform bound on the individual lengths controls the empty maximum too. -/
theorem prefixMax_le {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, ‖gramSchmidt ℝ (prefixVector a) i‖ ≤ r) : prefixMax a ≤ r := by
  change (Finset.univ.sup fun i : Fin d => ‖gramSchmidt ℝ (prefixVector a) i‖₊ : ℝ≥0) ≤
    (⟨r, hr⟩ : ℝ≥0)
  exact Finset.sup_le fun i _ => h i

/-- Use the length test of `ShortRank.gsPrefix` directly for a chart of
the first `d` columns. There is no condition on columns after this cut. -/
theorem prefixMax_le_of_gsPrefix (V : (Fin m → ℝ) →ₗ[ℝ] E) {R : ℝ} (hR : 0 ≤ R)
    (hd : d ≤ m) (hv : ∀ i, prefixVector a i = CVP.FlagBasis.column V (Fin.castLE hd i))
    (hcut : d ≤ (ShortRank.gsPrefix V R).val) : prefixMax a ≤ 2 * R := by
  have he : prefixVector a = CVP.FlagBasis.column V ∘ Fin.castLE hd := funext hv
  refine prefixMax_le a (by positivity) fun i => ?_
  rw [he, gramSchmidt_prefix]
  exact ((ShortRank.le_gsPrefix_iff V hR).mp hcut).2 _ i.isLt

/-- The scalar center in the ambient space, evaluated on the later coordinates only. -/
def prefixCenter (t : E) (p : P) (i : Fin d) (z : Fin d → ℤ) : ℝ :=
  let g := gramSchmidt ℝ (prefixVector a) i
  (-⟪g, S.starProjection ((a.representative p : E) - t) +
    ∑ j ∈ Finset.Ioi i, z j • prefixVector a j⟫_ℝ) / ‖g‖ ^ 2

theorem gsCenter_ambient (h : Compatible a I B) (t : E) (p : P) (i : Fin d) (z : Fin d → ℤ) :
    gsCenter B (shift a I t p) i z = prefixCenter a t p i z := by
  let J := S.subtypeₗᵢ.comp I.symm.toLinearIsometry
  have hc (j : Fin d) : J (B.realBasis j) = prefixVector a j := by
    change (I.symm (B.realBasis j) : E) = _
    rw [← compatible_column a I B h, I.symm_apply_apply]
    rfl
  have hs : J (shift a I t p) = S.starProjection ((a.representative p : E) - t) := by
    change (I.symm (shift a I t p) : E) = _
    rw [shift, I.symm_apply_apply]
  have hg : J (gsVector B i) = gramSchmidt ℝ (prefixVector a) i := gsVector_ambient a I B h i
  rw [gsCenter_eq, ← J.inner_map_map, hg, map_add, hs, map_sum, norm_gsVector a I B h]
  simp only [map_zsmul, hc, prefixCenter]

/-- Scalar widths evaluated with the original ordered prefix vectors. -/
def prefixWidth (s : ℝ) (i : Fin d) : ℝ := s / ‖gramSchmidt ℝ (prefixVector a) i‖

variable (hspan : Submodule.span ℝ (slice K S : Set E) = S)
    (hfin : Module.finrank ℝ S = d) (t : E) {s : ℝ}
    (hn : 4 ≤ n₀) (hd : d ≤ n₀) (hwide : prefixMax a * (n₀ : ℝ) ^ 2 ≤ s)

include hwide in
theorem basis_wide : gsMax (basis a hspan I) * (n₀ : ℝ) ^ 2 ≤ s := by
  rwa [gsMax_eq_prefixMax a I _ (basis_compatible a hspan I)]

include hspan hfin hn hwide in
theorem prefixWidth_pos (i : Fin d) : 0 < prefixWidth a s i := by
  let J := isometry hfin
  have hw := basis_wide a J hspan hwide
  rw [prefixWidth, ← gsWidth_ambient a J _ (basis_compatible a hspan J)]
  exact gsWidth_pos _ (width_pos_of_index _ hn hw i) i

/-- The reverse law constructed directly from the chart. No Euclidean
basis, scalar estimates, or fiber totals are inputs to this constructor. -/
def chartLaw : LeafTV.ReverseLaw P (Fin d → ℤ) :=
  reverseLaw a (isometry hfin) (basis a hspan (isometry hfin)) t hn hd
    (basis_wide a (isometry hfin) hspan hwide)

/-- The precise reverse scan in the original coordinates, also at rank zero. -/
theorem chartLaw_draw (p : P) :
    (chartLaw a hspan hfin t hn hd hwide).draw p =
      reversePMF 0 d (fun i z =>
        scalarPMF (prefixWidth_pos a hspan hfin hn hwide i) (prefixCenter a t p i z)) := by
  rw [chartLaw, reverseLaw_draw_reversePMF]
  apply congrArg (reversePMF 0 d)
  funext i z
  apply PMF.ext
  intro k
  have h := basis_compatible a hspan (isometry hfin)
  rw [scalarPMF_apply, scalarPMF_apply, gsCenter_ambient a _ _ h,
    gsWidth_ambient a _ _ h, prefixWidth]

theorem chartLaw_f (p : P) (z : Fin d → ℤ) :
    (chartLaw a hspan hfin t hn hd hwide).f p z =
      weight s (S.starProjection ((a.representative p : E) - t) + (a.directions z : E)) :=
  reverseLaw_f a _ _ t hn hd _ (basis_compatible a hspan (isometry hfin)) p z

theorem chartLaw_G (p : P) (z : Fin d → ℤ) :
    (chartLaw a hspan hfin t hn hd hwide).G p z =
      ∏ i, scalarTheta (prefixWidth a s i) (prefixCenter a t p i z) := by
  rw [chartLaw, reverseLaw_G, gpvNormalizer_eq]
  have h := basis_compatible a hspan (isometry hfin)
  simp_rw [gsWidth_ambient a _ _ h, gsCenter_ambient a _ _ h, prefixWidth]

theorem chartLaw_D :
    (chartLaw a hspan hfin t hn hd hwide).D = ∏ i, prefixWidth a s i := by
  rw [chartLaw, reverseLaw_D, ← prod_gsWidth_eq_volumeFactor]
  simp_rw [gsWidth_ambient a _ _ (basis_compatible a hspan (isometry hfin)), prefixWidth]

theorem chartLaw_epsilon : (chartLaw a hspan hfin t hn hd hwide).ε =
    2 * (n₀ : ℝ) * (1 / 2 : ℝ) ^ (n₀ ^ 3) := rfl

/-- Multiplying by the suffix weight recovers the full unnormalized target. -/
theorem chartLaw_weight_pair (p : P) (z : Fin d → ℤ) :
    weight s (-Sᗮ.starProjection t + (p : E)) * (chartLaw a hspan hfin t hn hd hwide).f p z =
      weight s ((a.split (p, z) : E) - t) := by
  rw [chartLaw_f, a.weight_pair]

section FullLaw

open GDD.Prob

/-- Normalize the ambient Gaussian using convergence on the discrete group. -/
def ambientWeights (K : AddSubgroup E) [DiscreteTopology K] (t : E) {s : ℝ} (hs : 0 < s) :
    LeafTV.Weights K where
  w x := weight s (-t + (x : E))
  nonneg _ := (weight_pos ..).le
  total_pos := CVP.GaussianMass.shift_pos K hs (-t)

variable [DiscreteTopology K] (hs : 0 < s)

theorem ambientWeights_mass (x : K) :
    ((ambientWeights K t hs).pmf x).toReal = weight s ((x : E) - t) / shifted K s (-t) := by
  rw [LeafTV.Weights.mass, sub_eq_add_neg, add_comm (x : E)]
  rfl

include a hspan hfin hn hd hwide hs in
/-- The projected series is summable because every fiber contributes at
least the same positive multiple of its suffix weight. Only the original
group is assumed discrete. -/
theorem suffix_summable : Summable (fun p : P => weight s (-Sᗮ.starProjection t + (p : E))) := by
  let R := chartLaw a hspan hfin t hn hd hwide
  let F (y : P × (Fin d → ℤ)) := weight s (-t + (a.split y : E))
  have hF : Summable F :=
    (CVP.GaussianMass.summable K hs (-t)).comp_injective a.split.injective
  have hsum := ((summable_prod_of_nonneg (f := F) (fun _ => (weight_pos ..).le)).mp hF).2
  refine Summable.of_nonneg_of_le (fun _ => (weight_pos ..).le) ?_
    (hsum.div_const (R.D * (1 - R.ε)))
  intro p
  have he (z : Fin d → ℤ) : F (p, z) = weight s (-Sᗮ.starProjection t + (p : E)) * R.f p z := by
    unfold F R
    rw [chartLaw_weight_pair, sub_eq_add_neg, add_comm]
  rw [le_div_iff₀ R.lower_pos]
  simp_rw [he, tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (R.fiber_bounds p).1 (weight_pos ..).le

/-- The proposal's suffix weights contain no prefix normalizers. -/
def suffixWeights : LeafTV.Weights P where
  w p := weight s (-Sᗮ.starProjection t + (p : E))
  nonneg _ := (weight_pos ..).le
  total_pos := (suffix_summable a hspan hfin t hn hd hwide hs).tsum_pos
    (fun _ => (weight_pos ..).le) 0 (weight_pos ..)

/-- The globally normalized ideal, transported by the actual chart bijection,
is exactly the ambient Gaussian. This identifies its full denominator by
reindexing the unnormalized series. -/
theorem ideal_map_split :
    ((chartLaw a hspan hfin t hn hd hwide).ideal
      (suffixWeights a hspan hfin t hn hd hwide hs)).map a.split =
        (ambientWeights K t hs).pmf := by
  let R := chartLaw a hspan hfin t hn hd hwide
  let W := suffixWeights a hspan hfin t hn hd hwide hs
  let U := ambientWeights K t hs
  have he (y : P × (Fin d → ℤ)) : R.idealMass W y = U.w (a.split y) := by
    obtain ⟨p, z⟩ := y
    change weight s (-Sᗮ.starProjection t + (p : E)) *
      (chartLaw a hspan hfin t hn hd hwide).f p z = weight s (-t + (a.split (p, z) : E))
    rw [chartLaw_weight_pair, sub_eq_add_neg, add_comm]
  have htot : (∑' y, R.idealMass W y) = ∑' x, U.w x :=
    (tsum_congr he).trans (a.split.tsum_eq U.w)
  apply PMF.ext
  intro x
  obtain ⟨⟨p, z⟩, rfl⟩ := a.split.surjective x
  rw [map_apply_of_injective _ a.split.injective]
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  change (R.ideal W (p, z)).toReal = (U.pmf (a.split (p, z))).toReal
  rw [R.ideal_mass, U.mass, htot]
  exact congrArg (· / ∑' x, U.w x) (he (p, z))

/-- Drawing the uncorrected projected Gaussian and then running the GPV
scan costs at most the single product error against the ambient target. -/
theorem tvDist_chartLaw_le :
    tvDist (LeafTV.leaf (suffixWeights a hspan hfin t hn hd hwide hs).pmf
      (chartLaw a hspan hfin t hn hd hwide).draw a.split)
        (ambientWeights K t hs).pmf ≤ epsilon n₀ := by
  rw [LeafTV.leaf_eq_map, ← ideal_map_split a hspan hfin t hn hd hwide hs]
  exact (tvDist_map_le _ _ _).trans ((chartLaw a hspan hfin t hn hd hwide).tvDist_full_le _)

end FullLaw

end CVPRelease.GPVChart
