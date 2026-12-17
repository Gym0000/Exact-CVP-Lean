import ExactCVP.ReleaseMixtureBound

/-! # Transport along a witness for the coefficient norms

The image of an integer coefficient may live in a different ambient dimension.
The direction sampler only uses the rank. Its proof can use a square real basis
with matching norms, both for counting and for decoding shortest kernel replies.
-/

namespace CVPRelease.Mixture

open GDD.Lattice GDD.External GDD.External.SD16 GDD.Prob
open scoped Matrix

variable {n m : ℕ} {A : Basis n} {P : Coeff n → E m}

/-- Equality of norms at every integer coefficient, including zero. -/
def SameNorm (A : Basis n) (P : Coeff n → E m) : Prop :=
  ∀ c, ‖A.point c‖ = ‖P c‖

/-- Count coefficients in the closed ball. For an injective rectangular basis
this also counts its distinct lattice points there. -/
noncomputable def coeffCount (P : Coeff n → E m) (x : E m) : ℕ :=
  {d | ‖P d‖ ≤ ‖x‖}.ncard

theorem SameNorm.count_eq (hP : SameNorm A P) (c : Coeff n) :
    coeffCount P (P c) = Net.withinCount A (A.point c) := by
  rw [coeffCount, ← Set.ncard_image_of_injective _ A.point_injective,
    Net.withinCount,
    ← Set.ncard_eq_toFinset_card _ (GFH.lattice_closedBall_finite A.points ‖A.point c‖)]
  apply congrArg Set.ncard
  ext v
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨Metric.mem_closedBall.mpr ?_, A.point_mem d⟩
    rw [dist_zero_right, hP d, hP c]
    exact hd
  · rintro ⟨hv, hm⟩
    obtain ⟨d, rfl⟩ := A.mem_points_iff.mp hm
    refine ⟨d, ?_, rfl⟩
    change ‖P d‖ ≤ ‖P c‖
    simpa only [Metric.mem_closedBall, dist_zero_right, hP d, hP c] using hv

/-- The rank estimate in the original ambient space. The sampler needs no
access to the norm witness, to the target, or to its coefficient. -/
theorem SameNorm.image_rank (hP : SameNorm A P) (K : Kernel n PMF) (hK : Forces K A)
    {x : E m} (hx : x ∈ Set.range P) (h0 : x ≠ 0)
    (H : ℕ) (hH : coeffCount P x ≤ 2 ^ H) :
    1 / (4718592 * ((H : ℝ) + 17) * (Range.binCount H : ℝ) ^ 2 * coeffCount P x) ≤
      eventProb (law K H) (some '' {c | P c = x}) := by
  obtain ⟨c, rfl⟩ := hx
  rw [hP.count_eq] at hH ⊢
  have hc : A.point c ≠ 0 := norm_pos_iff.mp ((hP c).symm ▸ norm_pos_iff.mpr h0)
  apply law_event_rank K _ A hK (A.point_mem c) hc H hH
  exact fun d hd => congrArg P (A.point_injective hd)

/-- The packing exponent depends on the rank `n`, even for an image in `E m`. -/
theorem SameNorm.image_rank_packing (hP : SameNorm A P) (K : Kernel n PMF) (hK : Forces K A)
    {U ell : ℝ} (b : ℕ) (hell : 0 < ell) (hmin : ell ≤ firstMinimum A.points)
    (hb : 1 + 2 * U / ell ≤ (2 : ℝ) ^ b)
    {x : E m} (hx : x ∈ Set.range P) (h0 : x ≠ 0) (hU : ‖x‖ ≤ U) :
    1 / (4718592 * (((n * b : ℕ) : ℝ) + 17) * (Range.binCount (n * b) : ℝ) ^ 2 *
      coeffCount P x) ≤ eventProb (law K (n * b)) (some '' {c | P c = x}) := by
  apply hP.image_rank K hK hx h0
  obtain ⟨c, rfl⟩ := hx
  rw [hP.count_eq]
  exact Range.withinCount_packing A hell hmin hb _ ((hP c).le.trans hU)

/-- Exact coefficients for the query with image map `c ↦ P (D *ᵥ c)`. -/
def shortestReplies (P : Coeff n → E m) (D : Forced.IntMatrix n) : Set (Coeff n) :=
  {c | c ≠ 0 ∧ ∀ d : Coeff n, d ≠ 0 → ‖P (D *ᵥ c)‖ ≤ ‖P (D *ᵥ d)‖}

variable {p : ℕ} {z : GFH.Residues n p} {D : Forced.IntMatrix n}

/-- Transfer shortestness to the square witness on every accepted modulus. -/
theorem SameNorm.shortest [NeZero p] (hP : SameNorm A P) (hD : kernelChange z = some D)
    {c : Coeff n} (hc : c ∈ shortestReplies P D) :
    IsShortest (kernelLattice A z) (A.point (D *ᵥ c)) := by
  let hd := kernelChange_det_ne_zero hD
  let Q := changeBasis A D hd
  rw [← kernelBasis_correct A hD hd, ← changeBasis_point A D hd]
  refine ⟨Q.point_mem c, (point_ne_zero_iff Q c).mpr hc.1, ?_⟩
  intro w hw hw0
  obtain ⟨d, rfl⟩ := Q.mem_points_iff.mp hw
  have hd0 := (point_ne_zero_iff Q d).mp hw0
  change ‖Q.point c‖ ≤ ‖Q.point d‖
  unfold Q
  rw [changeBasis_point, changeBasis_point, hP _, hP _]
  exact hc.2 d hd0

/-- The mass comparison for a rectangular image requires no assumption on
how ties are resolved and no restriction on the other replies. -/
theorem SameNorm.forced_mass [Fact p.Prime] (hP : SameNorm A P) (hD : kernelChange z = some D)
    {r : ℝ} {y : Direction n} (hf : Net.Forced A r y z) (μ : PMF (Coeff n)) :
    eventProb μ (shortestReplies P D) ≤ eventProb (μ.map (Forced.decode D)) {y.val} := by
  rw [eventProb_map]
  apply eventProb_mono
  intro c hc
  have hw := hP.shortest hD hc
  exact (Forced.replyDirection_point A _ hw).symm.trans (congrArg Subtype.val (hf _ hw).2)

/-- A reliable reply law for each accepted prime query suffices for the
kernel contract. Neither the query representation nor the ambient dimension
enters the subsequent averaging argument. -/
theorem SameNorm.forces (hP : SameNorm A P) (K : Kernel n PMF)
    (hK : ∀ {p : ℕ} [Fact p.Prime] (z : GFH.Residues n p) {D : Forced.IntMatrix n},
      kernelChange z = some D → ∃ μ : PMF (Coeff n),
        (2 : ℝ) / 3 ≤ eventProb μ (shortestReplies P D) ∧ K p z = μ.map (Forced.decode D)) :
    Forces K A := by
  intro p inst r y z hf
  obtain ⟨D, hD⟩ := kernelChange_exists_of_prime z
  obtain ⟨μ, hμ, he⟩ := hK z hD
  rw [he]
  exact hμ.trans (hP.forced_mass hD hf μ)

end CVPRelease.Mixture
