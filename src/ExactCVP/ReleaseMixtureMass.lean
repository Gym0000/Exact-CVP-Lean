import ExactCVP.ReleaseMixtureLaw

/-! # Exact masses of the individual draws and of padding

Padding is the only source of `none`. On valid bins the signed multiplier
has exactly one word per signed value, including the lower endpoint.
-/

namespace CVPRelease.Mixture

open GDD.External GDD.External.SD16 GDD.Prob

variable {n : ℕ}

/-- The number of unpadded words, expressed as a sum of real indicators. -/
theorem valid_words (H : ℕ) :
    (∑ u : Fin (Range.binCount H), if u.val ≤ H then (1 : ℝ) else 0) = (H : ℝ) + 1 := by
  let last : Fin (Range.binCount H) := ⟨H, Range.lt_binCount le_rfl⟩
  have hfilter : (Finset.univ.filter fun u : Fin (Range.binCount H) => u.val ≤ H) =
      Finset.Iic last := by
    ext u
    rw [Finset.mem_filter, Finset.mem_Iic, and_iff_right (Finset.mem_univ _)]
    rfl
  rw [← Finset.sum_filter, hfilter, Finset.sum_const, Fin.card_Iic, nsmul_eq_mul, mul_one]
  simp [last]

/-- Exact probability of padding, independent of the kernel. Zero replies on
valid bins are values of the form `some 0` and do not contribute here. -/
theorem law_padding (K : Kernel n PMF) (H : ℕ) :
    (law K H none).toReal = 1 - ((H : ℝ) + 1) ^ 2 / (Range.binCount H : ℝ) ^ 2 := by
  have he : ({none} : Set (Option (Coeff n))) = (some '' (Set.univ : Set (Coeff n)))ᶜ := by
    ext o
    cases o <;> simp
  have hall (i j : ℕ) :
      Range.modulusMean i (branchMass K Set.univ i j) = 1 := by
    rw [← inRange_prob]
    simpa using eventProb_compl (inRange (exactDraws n) K i j) ∅
  rw [← eventProb_singleton, he, eventProb_compl, law_prob, Range.rangeMean,
    Range.binMean_eq_sum]
  have hmul (u v : Fin (Range.binCount H)) :
      (if u.val ≤ H ∧ v.val ≤ H then (1 : ℝ) else 0) =
        (if u.val ≤ H then (1 : ℝ) else 0) * (if v.val ≤ H then 1 else 0) := by
    by_cases hu : u.val ≤ H <;> simp [hu]
  simp_rw [hall, hmul, ← Finset.mul_sum, ← Finset.sum_mul, valid_words, sq]

/-- Every modulus in the half-open interval gets the same probability,
including the composite lower endpoint when the width exceeds one. -/
theorem candidate_prob (n i p : ℕ) :
    eventProb (((exactDraws n).word i).map (Range.candidate i)) {p} =
      if p ∈ Finset.Ico (2 ^ i) (2 * 2 ^ i) then 1 / (2 : ℝ) ^ i else 0 := by
  split
  · rename_i hp
    obtain ⟨t, rfl⟩ := Range.exists_candidate hp
    rw [eventProb_singleton, map_apply_of_injective _ (Range.candidate_injective i)]
    let : NeZero (Nat.pow 2 i) := ⟨Nat.ne_of_gt (Nat.two_pow_pos i)⟩
    change ((uniform (Fin (Nat.pow 2 i))) t).toReal = _
    rw [uniform, PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_fin, show Nat.pow 2 i = 2 ^ i from rfl, Nat.cast_pow, Nat.cast_ofNat, one_div]
  · rename_i hp
    have he : Range.candidate i ⁻¹' {p} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro t ht
      change Range.candidate i t = p at ht
      exact hp (ht ▸ Range.candidate_mem i t)
    rw [eventProb_map, he, eventProb_empty]

/-- Every residue vector has mass `p⁻ⁿ`, also for composite `p` and for `p = 1`. -/
theorem residue_prob (p : ℕ) [NeZero p] (z : GFH.Residues n p) :
    eventProb ((exactDraws n).residues p) {z} = 1 / (p : ℝ) ^ n := by
  change eventProb (Forced.uniformResidues n p) {z} = _
  rw [eventProb_singleton, Forced.uniformResidues, PMF.ofFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, one_div]

/-- The probability of a specified multiplier, also covering zero and both
sides of the half-open magnitude interval. -/
theorem signedCandidate_prob (n j : ℕ) (a : ℤ) :
    eventProb (((exactDraws n).signedWord j).map (Range.signedCandidate j)) {a} =
      if 2 ^ j ≤ a.natAbs ∧ a.natAbs < 2 ^ (j + 1) then 1 / (2 * (2 : ℝ) ^ j) else 0 := by
  split
  · rename_i ha
    obtain ⟨s, rfl⟩ := Range.exists_signedCandidate ha.1 ha.2
    rw [eventProb_singleton, map_apply_of_injective _ (Range.signedCandidate_injective j)]
    let : NeZero (Nat.pow 2 j) := ⟨Nat.ne_of_gt (Nat.two_pow_pos j)⟩
    change ((uniform (Bool × Fin (Nat.pow 2 j))) s).toReal = _
    rw [uniform, PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, show Nat.pow 2 j = 2 ^ j from rfl,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, one_div]
  · rename_i ha
    have he : Range.signedCandidate j ⁻¹' {a} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro s hs
      change Range.signedCandidate j s = a at hs
      apply ha
      have habs : a.natAbs = Range.candidate j s.2 := by
        rw [← hs, Range.signedCandidate]
        split <;> simp
      rw [habs, pow_succ']
      exact Finset.mem_Ico.mp (Range.candidate_mem j s.2)
    rw [eventProb_map, he, eventProb_empty]

/-- The exact mass of a signed primitive coefficient in a service branch.
Even erroneous replies are covered by the canonical decoding identity. -/
theorem service_branch_mass (B : Forced.RatMatrix n) (S : Forced.Solver n)
    (j p : ℕ) [NeZero p] (y : Direction n) {a : ℤ} (ha : a ≠ 0) :
    eventProb (branch (exactDraws n) (serviceKernel (exactDraws n) B S) j p) {a • y.val} =
      if 2 ^ j ≤ a.natAbs ∧ a.natAbs < 2 ^ (j + 1) then
        eventProb (Forced.directionLaw S B p) {y.val} / (2 * (2 : ℝ) ^ j)
      else 0 := by
  rw [service_branch, Forced.signed_exact S B _ y ha, signedCandidate_prob]
  split
  · rw [← div_eq_mul_one_div]
  · rw [mul_zero]

end CVPRelease.Mixture
