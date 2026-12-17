import ExactCVP.ReleaseResidueLaw

/-! # Replacing the residue draw in the direct movement law

All word draws, the direction kernel, the signed multiplication and the
padding convention are those of `Mixture.run`. The loss is incurred exactly
once, inside the branch selected by the first three words.
-/

namespace CVPRelease.Residue

open GDD.External GDD.External.SD16 GDD.Prob

/-- Keep the operations and all dyadic draws of the original program. -/
noncomputable def draws (n r : ℕ) : Mixture.Draws n PMF :=
  { Mixture.exactDraws n with residues := fun p _ => residues n p r }

variable {n : ℕ} (K : Mixture.Kernel n PMF)

/-- The modified law for an arbitrary conditional direction sampler. -/
noncomputable def law (H r : ℕ) : PMF (Option (Coeff n)) :=
  Mixture.run (draws n r) K H

/-- A common relative bound passes through an unchanged uniform word draw. -/
theorem word_bind_ge {β : Type} (n i : ℕ) (a : ℝ) (E : Set β)
    (F G : Fin (Nat.pow 2 i) → PMF β)
    (h : ∀ t, a * eventProb (F t) E ≤ eventProb (G t) E) :
    a * eventProb (((Mixture.exactDraws n).word i).bind F) E ≤
      eventProb (((Mixture.exactDraws n).word i).bind G) E := by
  rw [Mixture.word_bind_prob, Mixture.word_bind_prob, Range.uniformMean,
    Range.uniformMean, ← mul_div_assoc, Finset.mul_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun t _ => h t) (Nat.cast_nonneg _)

/-- The continuation first evaluates the supplied kernel, then draws the
signed word. No property of these conditional output distributions is needed. -/
theorem branch_ge (j p r : ℕ) [NeZero p] (E : Set (Coeff n)) :
    (1 - (1 / 2 : ℝ) ^ r) * eventProb (Mixture.branch (Mixture.exactDraws n) K j p) E ≤
      eventProb (Mixture.branch (draws n r) K j p) E :=
  residues_bind_ge r (fun z : GFH.Residues n p => (K p z).bind fun c =>
    ((Mixture.exactDraws n).signedWord j).map
      (fun s => Forced.scale (Range.signedCandidate j s) c)) E

/-- Average over every candidate, including all composites. -/
theorem inRange_ge (i j r : ℕ) (E : Set (Coeff n)) :
    (1 - (1 / 2 : ℝ) ^ r) * eventProb (Mixture.inRange (Mixture.exactDraws n) K i j) E ≤
      eventProb (Mixture.inRange (draws n r) K i j) E := by
  unfold Mixture.inRange
  apply word_bind_ge n i
  intro t
  let : NeZero (Range.candidate i t) := ⟨(Mixture.candidate_pos i t).ne'⟩
  exact branch_ge K j _ r E

/-- Even an event containing the padding result satisfies the comparison. -/
theorem atBins_ge (H r : ℕ) (u v : Fin (Range.binCount H)) (E : Set (Option (Coeff n))) :
    (1 - (1 / 2 : ℝ) ^ r) *
      eventProb (Mixture.atBins (Mixture.exactDraws n) K H u v) E ≤
      eventProb (Mixture.atBins (draws n r) K H u v) E := by
  unfold Mixture.atBins
  split
  · change _ * eventProb (PMF.map some _) E ≤ eventProb (PMF.map some _) E
    rw [eventProb_map, eventProb_map]
    exact inRange_ge K _ _ r _
  · exact mul_le_of_le_one_left (eventProb_nonneg _ _) (sub_le_self _ (by positivity))

/-- The full movement law preserves at least `1 - 2⁻ʳ` of the ideal mass of
every event. There is no condition on the kernel, the dimension or the bins. -/
theorem law_ge (H r : ℕ) (E : Set (Option (Coeff n))) :
    (1 - (1 / 2 : ℝ) ^ r) * eventProb (Mixture.law K H) E ≤ eventProb (law K H r) E := by
  unfold Mixture.law law Mixture.run
  apply word_bind_ge n (Nat.clog 2 (H + 1))
  intro u
  apply word_bind_ge n (Nat.clog 2 (H + 1))
  exact fun v => atBins_ge K H r u v E

/-- Consequently the total variation error is at most the single rejection budget. -/
theorem law_tvDist_le (H r : ℕ) :
    tvDist (Mixture.law K H) (law K H r) ≤ (1 / 2 : ℝ) ^ r := by
  apply (tvDist_le_iff_eventProb_sub_le _ _ _).mpr
  intro E
  have h := mul_le_of_le_one_right (show 0 ≤ (1 / 2 : ℝ) ^ r by positivity)
    (eventProb_le_one (Mixture.law K H) E)
  linarith only [law_ge K H r E, h]

/-- Rejection exhaustion has a residue fallback, so it creates no new padding. -/
theorem law_padding (H r : ℕ) :
    (law K H r none).toReal = 1 - ((H : ℝ) + 1) ^ 2 / (Range.binCount H : ℝ) ^ 2 := by
  rw [← Mixture.law_padding K H, ← eventProb_singleton, ← eventProb_singleton]
  let k := Nat.clog 2 (H + 1)
  let w := (Mixture.exactDraws n).word k
  change eventProb (w.bind fun u => w.bind fun v =>
      Mixture.atBins (draws n r) K H u v) {none} =
    eventProb (w.bind fun u => w.bind fun v =>
      Mixture.atBins (Mixture.exactDraws n) K H u v) {none}
  unfold w
  simp only [Mixture.word_bind_prob]
  apply congrArg Range.uniformMean
  funext u
  apply congrArg Range.uniformMean
  funext v
  unfold Mixture.atBins
  split
  · change eventProb (PMF.map some _) {none} = eventProb (PMF.map some _) {none}
    have he : (some : Coeff n → Option (Coeff n)) ⁻¹' {none} = ∅ := by ext; simp
    rw [eventProb_map, eventProb_map, he, eventProb_empty, eventProb_empty]
  · rfl

end CVPRelease.Residue
