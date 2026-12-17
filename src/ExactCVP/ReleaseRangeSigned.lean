import ExactCVP.ReleaseRangeAverage

/-! # A signed dyadic multiplier and a single good prime

The sign bit and the magnitude offset are independent. Every signed target
in the bin has one preimage, including those of magnitude exactly `2 ^ j`.
-/

open GDD.Lattice GDD.External GDD.External.SD16 CVPRelease.Net Finset

namespace CVPRelease.Range

/-- A sign bit followed by a `j`-bit magnitude offset. -/
def signedCandidate (j : ℕ) (s : Bool × Fin (Nat.pow 2 j)) : ℤ :=
  if s.1 then -(candidate j s.2 : ℤ) else (candidate j s.2 : ℤ)

theorem signedCandidate_injective (j : ℕ) : Function.Injective (signedCandidate j) := by
  rintro ⟨b, t⟩ ⟨d, u⟩ he
  have ht : 0 < candidate j t := (pow_pos (by decide) j).trans_le
    (mem_Ico.mp (candidate_mem j t)).1
  have hu : 0 < candidate j u := (pow_pos (by decide) j).trans_le
    (mem_Ico.mp (candidate_mem j u)).1
  cases b <;> cases d <;> simp [signedCandidate] at he ⊢
  · exact candidate_injective j he
  · omega
  · omega
  · exact candidate_injective j he

theorem exists_signedCandidate {j : ℕ} {a : ℤ} (hl : 2 ^ j ≤ a.natAbs)
    (hu : a.natAbs < 2 ^ (j + 1)) : ∃ s, signedCandidate j s = a := by
  rw [pow_succ'] at hu
  obtain ⟨t, ht⟩ := exists_candidate (mem_Ico.mpr ⟨hl, hu⟩)
  rcases le_total 0 a with ha | ha
  · exact ⟨(false, t), by simp [signedCandidate, ht, abs_of_nonneg ha]⟩
  · exact ⟨(true, t), by simp [signedCandidate, ht, abs_of_nonpos ha]⟩

/-- Exact mass, with the factor of two for the sign. -/
theorem signed_probability {j : ℕ} {a : ℤ} (hl : 2 ^ j ≤ a.natAbs)
    (hu : a.natAbs < 2 ^ (j + 1)) :
    uniformProb {s | signedCandidate j s = a} = 1 / (2 * (2 : ℝ) ^ j) := by
  obtain ⟨t, rfl⟩ := exists_signedCandidate hl hu
  have he : {s | signedCandidate j s = signedCandidate j t} = {t} := by
    ext s
    exact (signedCandidate_injective j).eq_iff
  rw [he, uniformProb, Set.ncard_singleton, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_one, Nat.cast_mul, show Nat.pow 2 j = 2 ^ j from rfl,
    Nat.cast_pow, Nat.cast_ofNat]

/-- Average a conditional probability over a signed guess and uniform residues. -/
noncomputable def signedMean {α : Type*} [Fintype α] (j : ℕ) (f : ℤ → α → ℝ) : ℝ :=
  uniformMean fun s => uniformMean (f (signedCandidate j s))

theorem signedMean_lower {α : Type*} [Fintype α] {j : ℕ} {a : ℤ}
    (hl : 2 ^ j ≤ a.natAbs) (hu : a.natAbs < 2 ^ (j + 1))
    {f : ℤ → α → ℝ} (hf : ∀ m z, 0 ≤ f m z) :
    uniformMean (f a) / (2 * (2 : ℝ) ^ j) ≤ signedMean j f := by
  rw [← mul_one_div, ← signed_probability hl hu]
  apply event_le_uniformMean _ (fun s => uniformMean_nonneg (hf (signedCandidate j s)))
  intro s hs
  exact le_of_eq (congrArg (fun m => uniformMean (f m)) (Eq.symm hs))

theorem GoodBins.modulus_bounds {H A N i j p : ℕ} (h : GoodBins H A N i j)
    (hp : p ∈ Ico (2 ^ i) (2 * 2 ^ i)) :
    32768 * N ≤ p ∧ p ≤ 131072 * N :=
  ⟨h.min_modulus.trans (mem_Ico.mp hp).1, (mem_Ico.mp hp).2.le.trans h.max_modulus⟩

variable {n H i j p : ℕ} [Fact p.Prime] (B : Basis n) {x : E n}

/-- The reciprocal count bound for a prime in the good interval, after
charging the exact cost of guessing the signed multiplier in its bin. -/
theorem point_rank_bin (hn : 1 ≤ n) (hx : x ∈ B.points) (h0 : x ≠ 0)
    (h : GoodBins H (multiplier B hx h0).natAbs (need B (coreRadius B hx h0)) i j)
    (hp : p ∈ Ico (2 ^ i) (2 * 2 ^ i))
    (pr : GFH.Residues n p → ℝ) (hpr : ∀ z, 0 ≤ pr z)
    (hc : ∀ z, Forced B (coreRadius B hx h0) (primitiveCore B x hx h0) z →
      (2 : ℝ) / 3 ≤ pr z) :
    1 / (786432 * (withinCount B x : ℝ)) ≤ uniformMean pr / (2 * (2 : ℝ) ^ j) := by
  obtain ⟨hl, hu⟩ := h.modulus_bounds hp
  have ha := Int.natAbs_pos.mpr (multiplier_spec B hx h0).1
  have hr := firstMinimum_le_coreRadius B hx h0
  have hy : primitiveCore B x hx h0 ∈ directionBall B (coreRadius B hx h0) :=
    (mem_directionBall B _ _).mpr le_rfl
  have hpoint := point_rank B _ _ _ x hn hr ha (norm_factor B hx h0).le hy hl hu pr hpr hc
  apply hpoint.trans
  apply div_le_div_of_nonneg_left (uniformMean_nonneg hpr) (by positivity)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h.min_abs) (by norm_num)

/-- No probability loss besides the actual signed draw is assumed here.
Only the correct signed coefficient and forced replies need a success estimate. -/
theorem point_rank_signed (hn : 1 ≤ n) (hx : x ∈ B.points) (h0 : x ≠ 0)
    (h : GoodBins H (multiplier B hx h0).natAbs (need B (coreRadius B hx h0)) i j)
    (hp : p ∈ Ico (2 ^ i) (2 * 2 ^ i))
    (f : ℤ → GFH.Residues n p → ℝ) (hf : ∀ m z, 0 ≤ f m z)
    (hc : ∀ z, Forced B (coreRadius B hx h0) (primitiveCore B x hx h0) z →
      (2 : ℝ) / 3 ≤ f (multiplier B hx h0) z) :
    1 / (786432 * (withinCount B x : ℝ)) ≤ signedMean j f :=
  (point_rank_bin B hn hx h0 h hp _ (hf _) hc).trans
    (signedMean_lower h.min_abs h.max_abs hf)

end CVPRelease.Range
