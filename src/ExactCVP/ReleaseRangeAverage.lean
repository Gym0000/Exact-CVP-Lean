import ExactCVP.ReleaseRangeBins
import ExactCVP.ReleaseRangePrimes

/-! # The three uniform draws

The two padded bin indices have the same fixed width. Only the third draw,
the translated modulus candidate, has a width that depends on an earlier draw.
All means are normalized by the full size of their respective sample spaces.
-/

open GDD.External.SD16 Finset

namespace CVPRelease.Range

variable {α : Type*} [Fintype α]

/-- Expectation of a real-valued function under the uniform distribution. -/
noncomputable def uniformMean (f : α → ℝ) : ℝ :=
  (∑ a, f a) / (Fintype.card α : ℝ)

theorem uniformMean_nonneg {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) : 0 ≤ uniformMean f :=
  div_nonneg (sum_nonneg fun a _ => hf a) (Nat.cast_nonneg _)

theorem single_le_uniformMean {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) (a : α) :
    f a / (Fintype.card α : ℝ) ≤ uniformMean f :=
  div_le_div_of_nonneg_right (single_le_sum (f := f) (fun b _ => hf b) (mem_univ a))
    (Nat.cast_nonneg _)

/-- Charge a lower bound only on a favorable event, retaining the full
denominator, even if all the other outcomes fail. -/
theorem event_le_uniformMean (s : Set α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    {c : ℝ} (hc : ∀ a ∈ s, c ≤ f a) :
    c * uniformProb s ≤ uniformMean f := by
  classical
  let S := s.toFinset
  have hs : (S.card : ℝ) * c ≤ ∑ a, f a := by
    calc
      _ = ∑ _a ∈ S, c := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ S, f a := sum_le_sum fun a ha => hc a (Set.mem_toFinset.mp ha)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => hf a
  rw [uniformProb, ← mul_div_assoc, mul_comm c, Set.ncard_eq_toFinset_card']
  exact div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)

/-- Draw the offset uniformly, including all composite candidates. -/
noncomputable def modulusMean (i : ℕ) (f : ℕ → ℝ) : ℝ :=
  uniformMean fun t : Fin (2 ^ i) => f (candidate i t)

/-- A conditional estimate for primes in this one half-open interval
suffices. No primality conditioning is used in the distribution itself. -/
theorem modulusMean_lower {i : ℕ} (hi : 15 ≤ i) {f : ℕ → ℝ}
    (hf : ∀ p ∈ Ico (2 ^ i) (2 * 2 ^ i), 0 ≤ f p) {c : ℝ} (hc : 0 ≤ c)
    (hp : ∀ p ∈ Ico (2 ^ i) (2 * 2 ^ i), p.Prime → c ≤ f p) :
    c / (6 * ((i : ℝ) + 1)) ≤ modulusMean i f := by
  rw [← mul_one_div]
  exact (mul_le_mul_of_nonneg_left (prime_probability i hi) hc).trans
    (event_le_uniformMean _ (fun t => hf _ (candidate_mem i t))
      (fun t ht => hp _ (candidate_mem i t) ht))

/-- Independent uniform padded bin draws. Unused words are failures, so
no modulus draw with more than `H + 16` bits is needed. -/
noncomputable def binMean (H : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  uniformMean fun u : Fin (binCount H) =>
    uniformMean fun v : Fin (binCount H) =>
      if u.val ≤ H ∧ v.val ≤ H then f (u.val + 16) v.val else 0

/-- Expanding the two draws exposes the denominator, including every padded pair. -/
theorem binMean_eq_sum (H : ℕ) (f : ℕ → ℕ → ℝ) :
    binMean H f =
      (∑ u : Fin (binCount H), ∑ v : Fin (binCount H),
        if u.val ≤ H ∧ v.val ≤ H then f (u.val + 16) v.val else 0) / (binCount H : ℝ) ^ 2 := by
  simp only [binMean, uniformMean, Fintype.card_fin, ← sum_div, div_div, sq]

/-- The mass of a single valid pair is exactly the reciprocal of the
square of the padded bin count. -/
theorem binMean_single {H i j : ℕ} (hi : 16 ≤ i) (hiH : i ≤ H + 16) (hj : j ≤ H)
    {f : ℕ → ℕ → ℝ} (hf : ∀ k l, 16 ≤ k → k ≤ H + 16 → l ≤ H → 0 ≤ f k l) :
    f i j / (binCount H : ℝ) ^ 2 ≤ binMean H f := by
  let u : Fin (binCount H) := ⟨i - 16, lt_binCount (by omega)⟩
  let v : Fin (binCount H) := ⟨j, lt_binCount hj⟩
  let g (s t : Fin (binCount H)) :=
    if s.val ≤ H ∧ t.val ≤ H then f (s.val + 16) t.val else 0
  have hg (s t) : 0 ≤ g s t := by
    unfold g
    split
    · exact hf _ _ (by omega) (by omega) (by omega)
    · exact le_rfl
  have huv : g u v = f i j := by
    change (if i - 16 ≤ H ∧ j ≤ H then f (i - 16 + 16) j else 0) = _
    rw [ite_eq_left ⟨by omega, hj⟩, Nat.sub_add_cancel hi]
  have hu := single_le_uniformMean (fun s => uniformMean_nonneg (hg s)) u
  have hv := single_le_uniformMean (hg u) v
  rw [huv, Fintype.card_fin] at hv
  rw [Fintype.card_fin] at hu
  rw [sq, ← div_div]
  exact (div_le_div_of_nonneg_right hv (Nat.cast_nonneg _)).trans hu

/-- Average the conditional success `q i j p` over both bin guesses
and the modulus candidate. -/
noncomputable def rangeMean (H : ℕ) (q : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  binMean H fun i j => modulusMean i (q i j)

/-- Nonnegativity is only needed on actually sampled triples. -/
def NonnegativeOnDraws (H : ℕ) (q : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ i j, 16 ≤ i → i ≤ H + 16 → j ≤ H →
    ∀ p ∈ Ico (2 ^ i) (2 * 2 ^ i), 0 ≤ q i j p

/-- Sum the contribution of every prime in one valid pair of bins.
The factor `H + 17` bounds `i + 1` independently of the witness. -/
theorem rangeMean_lower {H i j : ℕ} (hi : 16 ≤ i) (hiH : i ≤ H + 16) (hj : j ≤ H)
    {q : ℕ → ℕ → ℕ → ℝ} (hq : NonnegativeOnDraws H q)
    {c : ℝ} (hc : 0 ≤ c)
    (hp : ∀ p ∈ Ico (2 ^ i) (2 * 2 ^ i), p.Prime → c ≤ q i j p) :
    c / (6 * ((H : ℝ) + 17) * (binCount H : ℝ) ^ 2) ≤ rangeMean H q := by
  have hmean (k l : ℕ) (hk : 16 ≤ k) (hkH : k ≤ H + 16) (hl : l ≤ H) :
      0 ≤ modulusMean k (q k l) :=
    uniformMean_nonneg fun t => hq k l hk hkH hl _ (candidate_mem k t)
  have hden : 6 * ((i : ℝ) + 1) ≤ 6 * ((H : ℝ) + 17) := by
    have hi' : (i : ℝ) ≤ H + 16 := by exact_mod_cast hiH
    linarith
  rw [← div_div]
  apply le_trans _ (binMean_single hi hiH hj hmean)
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact (div_le_div_of_nonneg_left hc (by positivity) hden).trans
    (modulusMean_lower (by omega) (hq i j hi hiH hj) hc hp)

end CVPRelease.Range
