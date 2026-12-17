import ExactCVP.ReleaseMixtureProgram

/-! # Exact probability law of the draws

The actual law samples residues and evaluates the kernel before drawing the
multiplier. Commuting independent samples gives the order used in the range
estimate, with the same conditional probabilities for every positive modulus.
-/

namespace CVPRelease.Mixture

open GDD.External GDD.External.SD16 GDD.Prob

/-- Equal mass on each element of a nonempty finite type. -/
noncomputable def uniform (α : Type) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ENNReal)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (by simp))

theorem uniform_bind_prob {α β : Type} [Fintype α] [Nonempty α] (f : α → PMF β) (E : Set β) :
    eventProb ((uniform α).bind f) E = Range.uniformMean (fun a => eventProb (f a) E) := by
  rw [eventProb_bind, tsum_fintype]
  simp only [uniform, PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.mul_sum, Range.uniformMean, div_eq_inv_mul]

/-- Exact independent sampling. In particular the residue law requires only
a nonzero modulus, with no rounding of the individual residue probabilities. -/
noncomputable def exactDraws (n : ℕ) : Draws n PMF where
  pure := PMF.pure
  map := PMF.map
  bind := PMF.bind
  word i := by
    letI : NeZero (Nat.pow 2 i) := ⟨Nat.ne_of_gt (Nat.two_pow_pos i)⟩
    exact uniform _
  signedWord j := by
    letI : NeZero (Nat.pow 2 j) := ⟨Nat.ne_of_gt (Nat.two_pow_pos j)⟩
    exact uniform _
  residues p := Forced.uniformResidues n p

variable {n : ℕ} (K : Kernel n PMF)

/-- The exact PMF for an arbitrary conditional direction law. -/
noncomputable def law (H : ℕ) : PMF (Option (Coeff n)) :=
  run (exactDraws n) K H

/-- The actual rational-basis trial. Padding returns `none`. Every other pair
draws the modulus word, the residue, the program reply and the signed word. -/
noncomputable def trial (B : Forced.RatMatrix n) (S : Forced.Solver n) (H : ℕ) :
    PMF (Option (Coeff n)) :=
  program (exactDraws n) B S H

/-- The same distribution with padding and zero replies both represented by zero. -/
noncomputable def coefficients (B : Forced.RatMatrix n) (S : Forced.Solver n) (H : ℕ) :
    PMF (Coeff n) :=
  (trial B S H).map orZero

theorem serviceKernel_eq (B : Forced.RatMatrix n) (S : Forced.Solver n)
    (p : ℕ) [NeZero p] (z : GFH.Residues n p) :
    serviceKernel (exactDraws n) B S p z = Forced.program B z PMF.pure PMF.map S := rfl

/-- The branch law is the independent signed product, for composite moduli too. -/
theorem branch_eq_signed (j p : ℕ) [NeZero p] :
    branch (exactDraws n) K j p =
      Forced.signed ((Forced.uniformResidues n p).bind (K p))
        (((exactDraws n).signedWord j).map (Range.signedCandidate j)) := by
  rw [Forced.signed, PMF.bind_bind]
  simp only [PMF.map_comp]
  rfl

/-- On every positive modulus the actual program induces the full direction
law, followed by multiplication by the independently sampled signed candidate. -/
theorem service_branch (B : Forced.RatMatrix n) (S : Forced.Solver n)
    (j p : ℕ) [NeZero p] :
    branch (exactDraws n) (serviceKernel (exactDraws n) B S) j p =
      Forced.signed (Forced.directionLaw S B p)
        (((exactDraws n).signedWord j).map (Range.signedCandidate j)) := by
  rw [branch_eq_signed, Forced.directionLaw]
  have he : serviceKernel (exactDraws n) B S p = Forced.output S B :=
    funext fun z => Forced.program_output S B z
  rw [he]

/-- Exchange the two independent draws even when the first law has infinite support. -/
theorem signed_swap (μ : PMF (Coeff n)) (ν : PMF ℤ) :
    Forced.signed μ ν = ν.bind fun m => μ.map (Forced.scale m) :=
  PMF.bind_comm μ ν (fun c m => PMF.pure (Forced.scale m c))

/-- Conditional success for a fixed signed multiplier and residue. -/
noncomputable def scaledProb (E : Set (Coeff n)) (p : ℕ) [NeZero p] (m : ℤ)
    (z : GFH.Residues n p) : ℝ :=
  eventProb (K p z) (Forced.scale m ⁻¹' E)

/-- Exact averaging over all signs, offsets and residues, without any restriction
on the service or on the coefficient event. -/
theorem branch_prob (E : Set (Coeff n)) (j p : ℕ) [NeZero p] :
    eventProb (branch (exactDraws n) K j p) E =
      Range.signedMean j (scaledProb K E p) := by
  rw [branch_eq_signed, signed_swap, PMF.bind_map]
  let : NeZero (Nat.pow 2 j) := ⟨Nat.ne_of_gt (Nat.two_pow_pos j)⟩
  change eventProb ((uniform (Bool × Fin (Nat.pow 2 j))).bind fun s =>
    ((uniform (GFH.Residues n p)).bind (K p)).map
      (Forced.scale (Range.signedCandidate j s))) E = _
  simp only [uniform_bind_prob, PMF.map_bind, eventProb_map, Range.signedMean]
  rfl

/-- Extend branch probabilities by zero at the unsampled modulus zero, solely
to give the total function of three natural numbers used by `Range.rangeMean`. -/
noncomputable def branchMass (E : Set (Coeff n)) (_i j p : ℕ) : ℝ :=
  if hp : p = 0 then 0 else
    let : NeZero p := ⟨hp⟩
    eventProb (branch (exactDraws n) K j p) E

theorem branchMass_eq (E : Set (Coeff n)) (i j p : ℕ) [NeZero p] :
    branchMass K E i j p = eventProb (branch (exactDraws n) K j p) E := by
  rw [branchMass, dite_eq_right (NeZero.ne p)]

theorem word_bind_prob {α : Type} (i : ℕ) (f : Fin (Nat.pow 2 i) → PMF α) (E : Set α) :
    eventProb (((exactDraws n).word i).bind f) E =
      Range.uniformMean (fun t => eventProb (f t) E) := by
  let : NeZero (Nat.pow 2 i) := ⟨Nat.ne_of_gt (Nat.two_pow_pos i)⟩
  exact uniform_bind_prob f E

/-- Modulus sampling keeps every offset in its original place in the average. -/
theorem inRange_prob (E : Set (Coeff n)) (i j : ℕ) :
    eventProb (inRange (exactDraws n) K i j) E =
      Range.modulusMean i (branchMass K E i j) := by
  unfold inRange
  change eventProb (((exactDraws n).word i).bind _) E = _
  rw [word_bind_prob, Range.modulusMean]
  apply congrArg Range.uniformMean
  funext t
  let : NeZero (Range.candidate i t) := ⟨(candidate_pos i t).ne'⟩
  exact (branchMass_eq K E i j (Range.candidate i t)).symm

theorem none_prob {α : Type} (E : Set α) :
    eventProb (PMF.pure (none : Option α)) (some '' E) = 0 := by
  apply le_antisymm _ (eventProb_nonneg _ _)
  rw [← eventProb_empty (PMF.pure (none : Option α))]
  apply eventProb_mono_support
  simp [PMF.support_pure]

theorem atBins_prob (E : Set (Coeff n)) (H : ℕ) (u v : Fin (Range.binCount H)) :
    eventProb (atBins (exactDraws n) K H u v) (some '' E) =
      if u.val ≤ H ∧ v.val ≤ H then
        Range.modulusMean (u.val + 16) (branchMass K E (u.val + 16) v.val)
      else 0 := by
  rw [atBins]
  split
  · change eventProb (PMF.map some _) _ = _
    rw [eventProb_map, Set.preimage_image_eq E (fun _ _ h => Option.some.inj h), inRange_prob]
  · exact none_prob E

/-- Exact total probability, with both padded draws and with composites retained. -/
theorem law_prob (E : Set (Coeff n)) (H : ℕ) :
    eventProb (law K H) (some '' E) = Range.rangeMean H (branchMass K E) := by
  change eventProb (((exactDraws n).word (Nat.clog 2 (H + 1))).bind fun u =>
    ((exactDraws n).word (Nat.clog 2 (H + 1))).bind fun v =>
      atBins (exactDraws n) K H u v) _ = _
  simp only [word_bind_prob, Range.rangeMean, Range.binMean]
  apply congrArg Range.uniformMean
  funext u
  apply congrArg Range.uniformMean
  exact funext fun v => atBins_prob K E H u v

end CVPRelease.Mixture
