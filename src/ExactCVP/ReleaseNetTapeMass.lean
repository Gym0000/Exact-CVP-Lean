import ExactCVP.ReleaseNetTapeLaw
import ExactCVP.ReleaseNetTapeQuery

/-!
# Marginal checks on the host tape

Padding depends only on the two bin words. The modulus and signed
multiplier probabilities refer to their respective reserved blocks,
before any pivot or service outcome is observed.
-/

namespace CVPRelease.NetTape

open Draw GDD.Prob

variable {m n H : ℕ}

/-- At height zero neither bin takes any bits, and the sign still takes one. -/
theorem length_zero (n : ℕ) : length n 0 = 16 + n * 17 + 1 := by
  rw [length_eq]
  simp

/-- Height zero allows only bin pair (0,0). No modulus or residue outcome
can create padding at this height. -/
theorem no_padding_zero (A : Spec.Basis m n) (x : Tape n 0) : prepare A 0 x ≠ .padding := by
  rcases hx : unpack n 0 x with ⟨u, v, t, r, s⟩
  rw [Ne, prepare_padding_iff A hx]
  have hu : u.val < 1 := u.isLt
  have hv : v.val < 1 := v.isLt
  omega

/-- Total mass lost to padding, without counting rejected pivots as padding. -/
theorem padding_prob (A : Spec.Basis m n) (H : ℕ) :
    eventProb ((uniform (Tape n H)).map (prepare A H)) {.padding} =
      1 - ((H : ℝ) + 1) ^ 2 / (Range.binCount H : ℝ) ^ 2 := by
  let : NeZero (Range.binCount H) := ⟨(Range.binCount_pos H).ne'⟩
  let good (x : Tape n H) := decide ((unpack n H x).1.val ≤ H ∧ (unpack n H x).2.1.val ≤ H)
  have he : prepare A H ⁻¹' {Plan.padding} = (good ⁻¹' {true})ᶜ := by
    ext x
    rcases hx : unpack n H x with ⟨u, v, t, r, s⟩
    change prepare A H x = .padding ↔ ¬ good x = true
    rw [prepare_padding_iff A hx]
    simp only [good, hx, decide_eq_true_eq]
    omega
  have law : (uniform (Tape n H)).map good =
      ((Mixture.uniform (Bin H)).bind fun u => (Mixture.uniform (Bin H)).bind fun v =>
        PMF.pure (decide (u.val ≤ H ∧ v.val ≤ H))) := by
    have e := unpack_bind n H (fun u v _ _ _ => PMF.pure (decide (u.val ≤ H ∧ v.val ≤ H)))
    simp only [PMF.bind_const] at e
    exact e
  rw [eventProb_map, he, eventProb_compl, ← eventProb_map, law]
  have term (u v : Bin H) :
      eventProb (PMF.pure (decide (u.val ≤ H ∧ v.val ≤ H))) {true} =
        (if u.val ≤ H then (1 : ℝ) else 0) * (if v.val ≤ H then 1 else 0) := by
    rw [eventProb_singleton, PMF.pure_apply]
    by_cases hu : u.val ≤ H <;> by_cases hv : v.val ≤ H <;> simp [hu, hv]
  simp only [Mixture.uniform_bind_prob, term, Range.uniformMean, Fintype.card_fin,
    ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul, Mixture.valid_words, div_div, sq]

/-- Conditional on the first valid bin, every modulus in its interval
is equally likely. -/
theorem modulus_prob {u : ℕ} (hu : u ≤ H) (p : ℕ) :
    let i := u + 16
    eventProb ((uniform (Bits (H + 16))).map (fun t => Range.candidate i (offset i t))) {p} =
      if p ∈ Finset.Ico (2 ^ i) (2 * 2 ^ i) then 1 / (2 : ℝ) ^ i else 0 := by
  intro i
  change eventProb ((uniform (Bits (H + 16))).map (Range.candidate i ∘ offset i)) _ = _
  rw [← PMF.map_comp, offset_uniform (Nat.add_le_add_right hu 16)]
  exact Mixture.candidate_prob 0 i p

/-- The residue block keeps the exhaustion mass at zero, in addition
to the ordinary mass of the zero word. This also covers composite bases. -/
theorem residue_prob {u : ℕ} (hu : u ≤ H) (t : Bits (H + 16)) :
    let i := u + 16
    let p := Range.candidate i (offset i t)
    ∀ z : GDD.External.GFH.Residues n p,
      eventProb ((uniform (Bits (Residue.budget n H 1))).map
        (Residue.paddedDraw n p H 1)) {z} =
          (1 - Weights.reject (p ^ n)) / (p : ℝ) ^ n +
            (if z = 0 then Weights.reject (p ^ n) else 0) := by
  intro i p z
  let : NeZero p := ⟨(Mixture.candidate_pos i (offset i t)).ne'⟩
  have h := Residue.paddedDraw_eq (H := H) (Residue.candidate_bitCount_le n 1 hu (offset i t))
  change eventProb ((Mixture.uniform _).map (Residue.paddedDraw n p H 1)) {z} = _
  rw [h, Residue.residues_atom, pow_one]

/-- A fixed multiplier has exactly one sign and magnitude word in its bin.
Extra bits in the block leave its probability unchanged. -/
theorem multiplier_prob {j : ℕ} (hj : j ≤ H) (a : ℤ) :
    eventProb ((uniform (Bits (H + 1))).map (fun s => Range.signedCandidate j (signed j s))) {a} =
      if 2 ^ j ≤ a.natAbs ∧ a.natAbs < 2 ^ (j + 1) then 1 / (2 * (2 : ℝ) ^ j) else 0 := by
  change eventProb ((uniform (Bits (H + 1))).map (Range.signedCandidate j ∘ signed j)) _ = _
  rw [← PMF.map_comp, signed_uniform hj]
  exact Mixture.signedCandidate_prob 0 j a

end CVPRelease.NetTape
