import ExactCVP.ReleaseMovesBudget

/-!
# Simultaneous coverage by one list of independent coefficients

Only the misses for a *fixed* center are multiplied. Centers may have
overlapping hit sets, and every center sees the very same list.
-/

namespace CVPRelease.Moves

open CVP CVP.FixedMoves CVP.ListCard CVP.GaussianMass CVP.NetMass
open GDD.Prob

variable {α ι : Type*}

/-- One expected hit per block suffices. The estimate includes zero blocks. -/
theorem iid_miss_le (μ : PMF α) (D : Set α) {B : ℕ}
    (hit : 1 ≤ (B:ℝ) * eventProb μ D) (t : ℕ) :
    eventProb (iidList μ (B*t)) {xs | ∀ x ∈ xs, x ∉ D} ≤ 1 / (2:ℝ)^t := by
  let p := eventProb μ D
  have step : 1 - p ≤ Real.exp (-p) := by linarith only [Real.add_one_le_exp (-p)]
  have two : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have power := pow_le_pow_left₀ (by norm_num) two t
  rw [← Real.exp_nat_mul, mul_one] at power
  change eventProb (iidList μ (B*t)) {xs | ∀ x ∈ xs, x ∈ Dᶜ} ≤ _
  rw [Cover.iid_all, eventProb_compl]
  refine (pow_le_pow_left₀ (sub_nonneg.mpr (eventProb_le_one μ D)) step _).trans ?_
  rw [← Real.exp_nat_mul]
  calc
    _ ≤ Real.exp (-(t:ℝ)) := by
      rw [Real.exp_le_exp, Nat.cast_mul, mul_neg, neg_le_neg_iff, mul_right_comm]
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) hit
    _ ≤ _ := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) power

/-- Binary confidence accounting for events on any common sample space.
No independence between members of the finite family is required. -/
theorem union_le (μ : PMF α) (I : Finset ι) (bad : ι → Set α) {H k : ℕ}
    (size : I.card ≤ 2^H)
    (each : ∀ i ∈ I, eventProb μ (bad i) ≤ 1 / (2:ℝ)^(H+k)) :
    eventProb μ (⋃ i ∈ I, bad i) ≤ 1 / (2:ℝ)^k := by
  refine (eventProb_biUnion_le μ I bad).trans ((Finset.sum_le_sum each).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have bound : (I.card:ℝ) ≤ 2^H := by exact_mod_cast size
  refine (mul_le_mul_of_nonneg_right bound (by positivity : (0:ℝ) ≤ 1 / 2^(H+k))).trans_eq ?_
  rw [pow_add]
  field_simp

variable {m n d u : ℕ} (A : Spec.Basis m n) {S : FasterSVP.RAM.Program} {ρ : ℝ}
    (hS : Spec.ExactSVP S ρ)

/-- The unmodified stream. The sole draw law is the finite-residue weak
sampler. Neither the squared width nor the requested confidence enters it. -/
noncomputable def stream (u R : ℕ) : PMF (List (Fin n → ℤ)) :=
  iidList (Weak.draw A S (Rect.cost hS) (Weak.height A u)) R

theorem stream_length {R : ℕ} {xs : List (Spec.Coeff n)}
    (hx : xs ∈ (stream A hS u R).support) : xs.length = R := by
  rw [stream, ← Routed.same_iid] at hx
  exact Poisson.iid_length _ _ _ hx

variable (hA : LinearIndependent ℚ A.col) {q : ℚ}
    (hq : 0 < q) (hd : 1 ≤ d) (hn : 132*d ≤ n)
    (hg : logRatio (groupOf A) (Real.sqrt (q:ℝ)) ≤ 17*d)
    (room : 4*n*Real.sqrt (q:ℝ) ≤ (2:ℝ)^u)

include hA hq hd hn hg room in
/-- The factor of two in the block size absorbs the half in `Weak.useful`. -/
theorem block_hit (z : groupOf A) (hz : z ∈ centers (groupOf A) (Real.sqrt (q:ℝ)) d)
    (hne : (z:Ambient m) ≠ 0) :
    1 ≤ (blockSize (Weak.height A u) d:ℝ) *
      eventProb (Weak.draw A S (Rect.cost hS) (Weak.height A u)) (Weak.close A z) := by
  have h := Weak.useful A hA hS u hq hd hn hg room z hz hne
  rw [div_le_iff₀ (by positivity)] at h
  rw [blockSize_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  linarith only [h]

include hA hq hd hn hg room in
/-- Exact coefficient-list law before clipping, with two spare confidence
bits. The deterministic head covers zero even if every draw is discarded. -/
theorem stream_failure (k : ℕ) :
    eventProb (stream A hS u (repetitions (Weak.height A u) d k))
      {xs | NetDepth.Covered A d q xs}ᶜ ≤ 1 / (2:ℝ)^(k+2) := by
  classical
  let s := Real.sqrt (q:ℝ)
  have hs : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast hq)
  have fin := centers_finite (groupOf A) hs d
  let H := Weak.height A u
  let μ := stream A hS u (repetitions H d k)
  let bad (z : groupOf A) : Set (List (Spec.Coeff n)) :=
    {xs | ∀ c ∈ 0 :: xs, c ∉ Weak.close A (z:Ambient m)}
  have size : fin.toFinset.card ≤ 2^H := by
    rw [← Set.ncard_eq_toFinset_card _ fin]
    exact centers_le A hA hs hn room
  have each (z : groupOf A) (hz : z ∈ fin.toFinset) :
      eventProb μ (bad z) ≤ 1 / (2:ℝ)^(H+(k+2)) := by
    by_cases h0 : (z:Ambient m) = 0
    · have noMiss : bad z = ∅ := by
        ext xs
        simp [bad, Weak.close, h0, Rect.point_zero]
      rw [noMiss, eventProb_empty]
      positivity
    have hit := block_hit A hS hA hq hd hn hg room z (fin.mem_toFinset.mp hz) h0
    have bound := iid_miss_le _ _ hit (H+(k+2))
    rw [← Nat.add_assoc H k 2] at bound ⊢
    refine (eventProb_mono μ ?_).trans bound
    exact fun _ miss c hc => miss c (List.mem_cons_of_mem _ hc)
  refine (eventProb_mono μ ?_).trans (union_le μ _ bad size each)
  intro xs fail
  by_contra none
  apply fail
  intro v hv small
  by_contra missing
  apply none
  exact Set.mem_iUnion₂.mpr ⟨⟨v, hv⟩, fin.mem_toFinset.mpr small,
    fun c hc near => missing ⟨c, hc, near⟩⟩

include hA hq hd hn hg room in
/-- Full net guarantee stated directly for the specified IID experiment. -/
theorem iid_covered (k : ℕ) :
    let H := Weak.height A u
    1 - 1 / (2:ℝ)^k ≤ eventProb
      (iidList (Weak.draw A S (Rect.cost hS) H)
        (Weak.tax H * 2^(132*d+1) * (H+k+2)))
      {xs | NetDepth.Covered A d q xs} := by
  intro H
  have fail := stream_failure A hS hA hq hd hn hg room k
  rw [eventProb_compl, stream, repetitions_eq] at fail
  have shrink : 1 / (2:ℝ)^(k+2) ≤ 1 / 2^k :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  exact sub_le_comm.mp (fail.trans shrink)

end CVPRelease.Moves
