import ExactCVP.ReleaseChart
import ExactCVP.ReleaseProjected

/-! # The product law has exactly the integer mark distribution of the tree -/
noncomputable section
namespace CVPRelease.Chart
open CVP CVP.RankGap CVP.IntegerAveraging CVP.ParityMass
open GDD.Prob CVPRelease.LeafTV
open scoped Classical ENNReal InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P L : AddSubgroup E} {S : Submodule ℝ E} {d n : ℕ}

variable [DiscreteTopology P] [DiscreteTopology L]
    (W : AddSubgroup L) (b : L ≃+ Vec n) (t : E) {s : ℝ}
    (a : Data (W.map L.subtype) P S d)
    (R : ReverseLaw P (Fin d → ℤ))

def weights (P : AddSubgroup E) [DiscreteTopology P] (S : Submodule ℝ E) (t : E)
    (hs : 0 < s) : Weights P where
  w := Projected.w P (-Sᗮ.starProjection t) s
  nonneg _ := (Projected.w_pos ..).le
  total_pos := Projected.tsum_w_pos P _ hs

def Matches (s : ℝ) :=
  ∀ p z, R.f p z =
    weight s (S.starProjection ((a.representative p:E)-t) + (a.directions z:E))

omit [DiscreteTopology L] in
theorem density (hs : 0 < s) (hr : Matches W t a R s) (y : P × (Fin d → ℤ)) :
    R.idealMass (weights P S t hs) y =
      Real.exp (Real.pi * offset P (-Sᗮ.starProjection t) / s^2) *
        weight s ((a.split y:E)-t) := by
  obtain ⟨p,z⟩ := y
  rw [a.weight_pair, ReverseLaw.idealMass, hr]
  simp only [weights, Projected.w, energy_scale, mul_assoc]

omit [DiscreteTopology L] in
theorem normalizer (hs : 0 < s) (hr : Matches W t a R s) :
    (∑' y, R.idealMass (weights P S t hs) y) =
      Real.exp (Real.pi * offset P (-Sᗮ.starProjection t) / s^2) *
        shifted (W.map L.subtype) s (-t) := by
  rw [← Normal.tsum_weight_sub W t s,
    ← a.split.tsum_eq (fun x => weight s ((x:E)-t)), ← tsum_mul_left]
  exact tsum_congr (density W t a R hs hr)

theorem mass_lift (hs : 0 < s) (hr : Matches W t a R s) (y : P × (Fin d → ℤ)) :
    R.ideal (weights P S t hs) y = Normal.mark W b t hs (lift W b a y) := by
  apply (ENNReal.toReal_eq_toReal_iff' ((R.ideal _).apply_ne_top y)
    ((Normal.mark W b t hs).apply_ne_top _)).mp
  have hy := (lift_range W b a _).mp (Set.mem_range_self y)
  change ((R.idealWeights (weights P S t hs)).pmf y).toReal = _
  rw [Weights.mass]
  change R.idealMass _ y / (∑' z, R.idealMass _ z) = _
  rw [density W t a R hs hr, normalizer W t a R hs hr, mul_div_mul_left _ _ (Real.exp_pos _).ne',
    Normal.mark_apply, ite_eq_left hy, lift, Normal.decode_coeff,
    ENNReal.toReal_ofReal (div_nonneg (weight_pos ..).le (Normal.shifted_pos W t hs).le)]

theorem push (hs : 0 < s) (hr : Matches W t a R s) :
    (R.ideal (weights P S t hs)).map (lift W b a) = Normal.mark W b t hs := by
  apply PMF.ext
  intro z
  rw [PMF.map_apply]
  by_cases hz : z ∈ Set.range (lift W b a)
  · obtain ⟨y,rfl⟩ := hz
    rw [tsum_eq_single y, ite_eq_left rfl]
    · exact mass_lift W b t a R hs hr y
    · intro x h
      exact ite_eq_right (fun e => h ((lift_injective W b a e).symm))
  · have off : b.symm z ∉ W := mt (lift_range W b a z).mpr hz
    rw [Normal.mark_apply,ite_eq_right off]
    exact tsum_eq_zero_iff.mpr fun y => ite_eq_right (fun e => hz ⟨y,e.symm⟩)

theorem tv (hs : 0 < s) (hr : Matches W t a R s)
    {A : Finset P} {μ : PMF P} {K : P → PMF (Fin d → ℤ)}
    {τ δ η : ℝ} (h : TableGuarantee (weights P S t hs) R A μ K τ δ η) :
    tvDist (leaf μ K (lift W b a)) (Normal.mark W b t hs) ≤ R.ε + τ + δ + η := by
  rw [← push W b t a R hs hr]
  exact h.tvDist_leaf_le _

end CVPRelease.Chart
