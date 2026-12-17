import ExactCVP.ReleaseMixtureLaw

/-! # Comparison with the prime-only estimate

The auxiliary trial counts the same event as the sampler on prime moduli.
On composite moduli it counts nothing. The comparison holds for every
coefficient event, before a basis, a target, or a reliability condition is fixed.
-/

namespace CVPRelease.Mixture

open GDD.Lattice GDD.External GDD.External.SD16 GDD.Prob

variable {n : ℕ} (K : Kernel n PMF) (E₀ : Set (Coeff n))

/-- The auxiliary experiment used in the range theorem. Its prime argument
is only needed for the analysis interface. -/
noncomputable def analysis : Range.Trial n where
  prob _ _ p hp m z :=
    let : NeZero p := ⟨hp.ne_zero⟩
    ⟨scaledProb K E₀ p m z, eventProb_nonneg _ _, eventProb_le_one _ _⟩

/-- Exact comparison at one modulus. Primality appears only in this estimate. -/
theorem analysis_branch (i j p : ℕ) :
    (analysis K E₀).branch i j p = if p.Prime then branchMass K E₀ i j p else 0 := by
  by_cases hp : p.Prime
  · let : Fact p.Prime := ⟨hp⟩
    rw [Range.Trial.branch, dite_eq_left hp, ite_eq_left hp, branchMass_eq, branch_prob]
    rfl
  · rw [Range.Trial.branch, dite_eq_right hp, ite_eq_right hp]

theorem analysis_branch_le (i j p : ℕ) :
    (analysis K E₀).branch i j p ≤ branchMass K E₀ i j p := by
  rw [analysis_branch]
  split
  · exact le_rfl
  · unfold branchMass
    split
    · exact le_rfl
    · exact eventProb_nonneg _ _

theorem uniformMean_mono {α : Type} [Fintype α] {f g : α → ℝ}
    (h : ∀ a, f a ≤ g a) : Range.uniformMean f ≤ Range.uniformMean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (Nat.cast_nonneg _)

/-- Monotonicity on all sampled triples, preserving both padding denominators. -/
theorem rangeMean_mono {H : ℕ} {f g : ℕ → ℕ → ℕ → ℝ}
    (h : ∀ i j, 16 ≤ i → i ≤ H + 16 → j ≤ H →
      ∀ p ∈ Finset.Ico (2 ^ i) (2 * 2 ^ i), f i j p ≤ g i j p) :
    Range.rangeMean H f ≤ Range.rangeMean H g := by
  unfold Range.rangeMean Range.binMean
  apply uniformMean_mono
  intro u
  apply uniformMean_mono
  intro v
  split
  · exact uniformMean_mono fun t => h _ _ (by omega) (by omega) (by omega) _
      (Range.candidate_mem _ t)
  · exact le_rfl

/-- Discarding all composite contributions can only decrease the probability
of returning a coefficient in the specified set. -/
theorem analysis_le_law (H : ℕ) :
    Range.rangeMean H (analysis K E₀).branch ≤ eventProb (law K H) (some '' E₀) := by
  rw [law_prob]
  exact rangeMean_mono fun i j _ _ _ p _ => analysis_branch_le K E₀ i j p

/-- Geometric contract for a direction kernel. The basis can be any witness for
the coefficient norms. No behavior on composites or on unforced ties is assumed. -/
def Forces (A : Basis n) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (r : ℝ) (y : Direction n) (z : GFH.Residues n p),
    Net.Forced A r y z → (2 : ℝ) / 3 ≤ eventProb (K p z) {y.val}

variable (A : Basis n) {x : E n}

/-- Scaling the forced reply by the correct signed multiplier produces the
target. This also works for any larger event containing the target coefficient. -/
theorem succeedsOnForced (hK : Forces K A) (hx : x ∈ A.points) (h0 : x ≠ 0)
    (hE : ∀ c, A.point c = x → c ∈ E₀) (H : ℕ) :
    (analysis K E₀).SucceedsOnForced A hx h0 H := by
  intro i j _ p _ hp inst z hf
  apply (hK p _ _ z hf).trans
  change eventProb (K p z) _ ≤
    eventProb (K p z) (Forced.scale (Range.multiplier A hx h0) ⁻¹' E₀)
  apply eventProb_mono
  apply Set.singleton_subset_iff.mpr
  apply hE
  rw [Forced.scale_eq, point_zsmul]
  exact (Range.multiplier_spec A hx h0).2.symm

/-- A nonzero ambient vector already certifies positive dimension. -/
theorem rank_pos_of_ne_zero (h0 : x ≠ 0) : 1 ≤ n := by
  cases n with
  | zero =>
    exfalso
    apply h0
    ext i
    exact Fin.elim0 i
  | succ n => exact Nat.succ_pos n

/-- The general rank estimate. The only conditional probability premise is
the direction kernel's guarantee on forced residues. -/
theorem law_event_rank (hK : Forces K A) (hx : x ∈ A.points) (h0 : x ≠ 0)
    (H : ℕ) (hH : Net.withinCount A x ≤ 2 ^ H) (hE : ∀ c, A.point c = x → c ∈ E₀) :
    1 / (4718592 * ((H : ℝ) + 17) * (Range.binCount H : ℝ) ^ 2 * Net.withinCount A x) ≤
      eventProb (law K H) (some '' E₀) :=
  (Range.trial_point_rank _ A (rank_pos_of_ne_zero h0) hx h0 H hH
    (succeedsOnForced K E₀ A hK hx h0 hE H)).trans (analysis_le_law K E₀ H)

/-- Rank estimate for the coefficients representing one lattice point. -/
theorem law_point_rank (hK : Forces K A) (hx : x ∈ A.points) (h0 : x ≠ 0)
    (H : ℕ) (hH : Net.withinCount A x ≤ 2 ^ H) :
    1 / (4718592 * ((H : ℝ) + 17) * (Range.binCount H : ℝ) ^ 2 * Net.withinCount A x) ≤
      eventProb (law K H) (some '' {c | A.point c = x}) :=
  law_event_rank K _ A hK hx h0 H hH fun _ h => h

/-- The actual point mass of each nonzero coefficient, without any choice of
a coordinate inverse in the sampler. -/
theorem law_coeff_rank (hK : Forces K A) (c : Coeff n) (hc : c ≠ 0)
    (H : ℕ) (hH : Net.withinCount A (A.point c) ≤ 2 ^ H) :
    1 / (4718592 * ((H : ℝ) + 17) * (Range.binCount H : ℝ) ^ 2 *
      Net.withinCount A (A.point c)) ≤ (law K H (some c)).toReal := by
  have h := law_event_rank K {c} A hK (A.point_mem c) ((point_ne_zero_iff A c).mpr hc)
    H hH (fun _ he => A.point_injective he)
  rwa [Set.image_singleton, eventProb_singleton] at h

end CVPRelease.Mixture
