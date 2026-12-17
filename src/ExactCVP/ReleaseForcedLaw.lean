import ExactCVP.ReleaseForcedGeometry

/-! # One service and the induced direction law

Only the residue and the input basis determine whether a call is made and what
matrix is sent. A rejected pivot returns zero. Neither branch tests any event.
-/

namespace CVPRelease.Forced

open GDD.Lattice GDD.External GDD.External.SD16 GDD.Prob

variable {n p : ℕ} (S : Solver n) (B : RatMatrix n)

/-- The conditional law for a fixed residue. The same kernel `S` serves all calls. -/
noncomputable def output (z : GFH.Residues n p) : PMF (Coeff n) :=
  match kernelChange z with
  | none => PMF.pure 0
  | some D => (S (query B D)).map (decode D)

theorem output_none {z : GFH.Residues n p} (hz : kernelChange z = none) :
    output S B z = PMF.pure 0 := by
  rw [output, hz]

theorem output_some {z : GFH.Residues n p} {D : IntMatrix n} (hz : kernelChange z = some D) :
    output S B z = (S (query B D)).map (decode D) := by
  rw [output, hz]

/-- Complete case split on the call, valid even when the modulus is composite. -/
theorem output_cases [NeZero p] (hB : B.det ≠ 0) (z : GFH.Residues n p) :
    (rationalKernelQuery B z = none ∧ output S B z = PMF.pure 0) ∨
    ∃ (D : IntMatrix n) (hQ : (query B D).det ≠ 0),
      kernelChange z = some D ∧ rationalKernelQuery B z = some (query B D) ∧
      (Basis.ofRat (query B D) hQ).points = kernelLattice (Basis.ofRat B hB) z ∧
      output S B z = (S (query B D)).map (decode D) := by
  cases hz : kernelChange z with
  | none => exact .inl ⟨by rw [rationalKernelQuery, hz]; rfl, output_none S B hz⟩
  | some D =>
    obtain ⟨hQ, hL⟩ := query_legal hB hz
    exact .inr ⟨D, hQ, rfl, query_eq B hz, hL, output_some S B hz⟩

/-- On an accepted forced query the entire exact-reply event maps into the target
singleton. Erroneous replies may contribute additional mass. -/
theorem forced_mass [Fact p.Prime] (hB : B.det ≠ 0) {r : ℝ} {y : Direction n}
    {z : GFH.Residues n p} {D : IntMatrix n} (hD : kernelChange z = some D)
    (hf : Net.Forced (Basis.ofRat B hB) r y z) :
    eventProb (S (query B D)) (exactReplies (query B D)) ≤
      eventProb (output S B z) {y.val} := by
  rw [output_some S B hD, eventProb_map]
  exact eventProb_mono _ fun _ hc => (forced_decode hB hD hf hc).2

/-- Realizes the conditional premise of `Net.noisy_direction`. -/
theorem forced_probability [Fact p.Prime] (hS : Reliable S) (hB : B.det ≠ 0)
    {r : ℝ} {y : Direction n} (z : GFH.Residues n p)
    (hf : Net.Forced (Basis.ofRat B hB) r y z) :
    (2 : ℝ) / 3 ≤ eventProb (output S B z) {y.val} := by
  obtain ⟨D, hD⟩ := kernelChange_exists_of_prime z
  obtain ⟨hQ, _⟩ := query_legal hB hD
  exact (hS _ hQ).trans (forced_mass S B hB hD hf)

/-- The required arithmetic mean over residues, for every good prime and direction. -/
theorem noisy_direction [Fact p.Prime] (hS : Reliable S) (hB : B.det ≠ 0)
    (r : ℝ) (y : Direction n) (hn : 1 ≤ n)
    (hr : firstMinimum (Basis.ofRat B hB).points ≤ r)
    (hp : 32768 * Net.need (Basis.ofRat B hB) r ≤ p)
    (hy : y ∈ directionBall (Basis.ofRat B hB) r) :
    1 / (3 * (p : ℝ)) ≤
      (∑ z : GFH.Residues n p, eventProb (output S B z) {y.val}) /
        (Fintype.card (GFH.Residues n p) : ℝ) :=
  Net.noisy_direction _ r y hn hr hp hy _ (fun _ => eventProb_nonneg _ _)
    (forced_probability S B hS hB)

/-- Uniform residue sampling requires only a positive modulus. -/
noncomputable def uniformResidues (n p : ℕ) [NeZero p] : PMF (GFH.Residues n p) :=
  PMF.ofFintype (fun _ => (Fintype.card (GFH.Residues n p) : ENNReal)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (by simp))

/-- The full experiment, including the random choice of residue. -/
noncomputable def directionLaw (p : ℕ) [NeZero p] : PMF (Coeff n) :=
  (uniformResidues n p).bind (output S B)

/-- The mixture identity holds for every event and includes the fallback branch. -/
theorem directionLaw_prob [NeZero p] (E : Set (Coeff n)) :
    eventProb (directionLaw S B p) E =
      (∑ z : GFH.Residues n p, eventProb (output S B z) E) /
        (Fintype.card (GFH.Residues n p) : ℝ) := by
  rw [directionLaw, eventProb_bind, tsum_fintype]
  simp only [uniformResidues, PMF.ofFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ← Finset.mul_sum, div_eq_inv_mul]

theorem directionLaw_lower [Fact p.Prime] (hS : Reliable S) (hB : B.det ≠ 0)
    (r : ℝ) (y : Direction n) (hn : 1 ≤ n)
    (hr : firstMinimum (Basis.ofRat B hB).points ≤ r)
    (hp : 32768 * Net.need (Basis.ofRat B hB) r ≤ p)
    (hy : y ∈ directionBall (Basis.ofRat B hB) r) :
    1 / (3 * (p : ℝ)) ≤ eventProb (directionLaw S B p) {y.val} := by
  rw [directionLaw_prob]
  exact noisy_direction S B hS hB r y hn hr hp hy

end CVPRelease.Forced
