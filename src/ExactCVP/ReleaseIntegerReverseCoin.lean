import ExactCVP.ReleaseIntegerReverseLaw

/-!
# Modal acceptance and the timeout atom

The zero exponent takes the active branch at every positive precision.
Its unreduced series registers stay equal, so even the largest coin word
accepts the mode. Exhaustion contributes additional mass to that same value.
-/

namespace CVPRelease.IntegerReverse

open GDD.Sampling
open IntegerSampler (ticket)
open ScalarBounds (exponentNum exponentDen)

private theorem zero_sum (v : ℤ) (n : ℕ) :
    (Series.partialSum 0 v n).num = (Series.partialSum 0 v n).den := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Series.partialSum, Series.ExpSum.step, mul_zero, add_zero, ih]

private theorem round_one (h : ℕ) (s : Series.ExpSum) (hd : 0 < s.den)
    (he : s.num = s.den) : Series.round h s = 2 ^ h := by
  refine le_antisymm (Expansion.round_le h hd he.ge) ?_
  have hl := (Expansion.round_residual h hd (hd.trans_eq he.symm)).1
  rw [he, pow_succ] at hl
  by_contra! ht
  have ht' : (Series.round h s : ℤ) + 1 ≤ (2 : ℤ) ^ h := by
    exact_mod_cast (show Series.round h s + 1 ≤ 2 ^ h from ht)
  have hz := mul_le_mul_of_nonneg_left ht' (show 0 ≤ 2 * s.den by positivity)
  linarith only [hd, hl, hz]

/-- Zero relative exponent gives the full dyadic numerator, for any
positive denominator, including a nontrivial common factor. -/
theorem coin_zero {h : ℕ} (hh : 0 < h) {y : ℤ} (hy : 0 < y) :
    Series.coin h 0 y = 2 ^ h := by
  have hpos : 0 < Int.ofNat h * y := mul_pos (show (0 : ℤ) < h by exact_mod_cast hh) hy
  simp only [Series.coin, ite_eq_right (not_le.mpr hpos), zero_mul]
  exact round_one h _ (Expansion.partialSum_den_pos le_rfl
    (mul_pos hy (AtanProof.piRatio_spec _).den_pos) _) (zero_sum _ _)

theorem ticket_mode {q : ℚ} (hq : 0 < q) (a : ℚ) {h : ℕ} (hh : 0 < h) :
    ticket q a h (ScalarDomain.shifted a).mode = 2 ^ h := by
  rw [IntegerSampler.ticket, ScalarBounds.exponentNum, ScalarBounds.gapNum,
    ScalarBounds.nearest_eq, sub_self, zero_mul]
  exact coin_zero hh (ScalarBounds.exponentDen_pos hq a)

/-- Cutoff equality is on the rejecting side of the integer test. -/
theorem ticket_cutoff (q a : ℚ) (h : ℕ) (k : ℤ)
    (hc : (h : ℤ) * exponentDen q a ≤ exponentNum q a k) : ticket q a h k = 0 := by
  change Int.ofNat h * exponentDen q a ≤ exponentNum q a k at hc
  rw [IntegerSampler.ticket, Series.coin, ite_eq_left hc]

/-- Every coin word succeeds at a valid index decoding to the mode. -/
theorem mode_accepts {q : ℚ} (hq : 0 < q) (a : ℚ) {b T h : ℕ} (hh : 0 < h)
    (u : Scalar.Roll (scalarIndexBits (.shifted a) b T) h)
    (hi : u.1.val < scalarWindowCount (.shifted a) b T)
    (hm : scalarWindowValue (.shifted a) b T u.1.val = (ScalarDomain.shifted a).mode) :
    scalarAttemptBits (.shifted a) b T h (ticket q a h) u =
      some (ScalarDomain.shifted a).mode := by
  apply (Scalar.attempt_some_iff ..).mpr
  exact ⟨hi, hm.symm, (ticket_mode hq a hh).symm ▸ u.2.isLt⟩

/-- The law of one index word followed by one coin word. -/
noncomputable def attemptLaw (q a δ : ℚ) : PMF (Option ℤ) :=
  let d := ScalarDomain.shifted a
  let b := scalarCeilWidth q
  let T := scalarBudgetT δ
  let h := scalarBudgetCoinBits δ
  (scalarAttemptRoll (scalarIndexBits d b T) h).map (scalarAttemptBits d b T h (ticket q a h))

theorem attempt_mass {q : ℚ} (hq : 0 < q) (a δ : ℚ) (k : ℤ) :
    let d := ScalarDomain.shifted a
    let b := scalarCeilWidth q
    let T := scalarBudgetT δ
    let h := scalarBudgetCoinBits δ
    (attemptLaw q a δ (some k)).toReal =
      (scalarWindow d b T).indicator (fun z => (ticket q a h z : ℝ) / ((2 ^ h : ℕ) : ℝ)) k /
        ((2 ^ scalarIndexBits d b T : ℕ) : ℝ) := by
  unfold attemptLaw
  rw [scalarAttemptRoll_map _ _ _ _ _ (fun k _ => (IntegerSampler.ticket_spec hq a _ k).1)]
  exact scalarAttempt_some _ _ _ _ _ _

/-- In particular no acceptance probability is lost at the mode. -/
theorem attempt_mode {q : ℚ} (hq : 0 < q) (a δ : ℚ) :
    let s := scalarIndexBits (.shifted a) (scalarCeilWidth q) (scalarBudgetT δ)
    (attemptLaw q a δ (some (ScalarDomain.shifted a).mode)).toReal = 1 / (2 : ℝ) ^ s := by
  have hh : 0 < scalarBudgetCoinBits δ := Nat.add_pos_left (by decide : 0 < 3) _
  rw [attempt_mass hq, Set.indicator_of_mem (scalarMode_mem_window _
    (scalarCeilWidth_pos _) (scalarBudgetT_pos _)), ticket_mode hq a hh,
    div_self (by positivity)]
  push_cast
  rfl

private theorem capped_mass (A : PMF (Option ℤ)) (m k : ℤ) (n : ℕ) :
    (cappedRejection A m n k).toReal =
      (∑ j ∈ Finset.range n, (A none).toReal ^ j) * (A (some k)).toReal +
        (A none).toReal ^ n * (PMF.pure m k).toReal := by
  induction n with
  | zero => simp [cappedRejection_zero_eq]
  | succ n ih =>
    rw [cappedRejection_succ_mass, ih, Finset.sum_range_succ']
    simp only [pow_succ, ← Finset.sum_mul, pow_zero]
    ring

variable {d : ℕ} {q : Fin d → ℚ}

theorem kernel_capped (p : ℕ) (q : Fin d → ℚ) (c : Fin d → State d → ℚ)
    (i : Fin d) (z : State d) :
    kernel p q c i z = cappedRejection (attemptLaw (q i) (c i z) (1 / 2 ^ p))
      (ScalarDomain.shifted (c i z)).mode (ScalarBounds.attempts p) := by
  rw [kernel_eq, ← ScalarBounds.scalarBudgetJ_dyadic]
  rfl

/-- The first term counts genuine successes, including successes at the mode.
The second is the probability of rejecting all slots, charged only to the mode. -/
theorem kernel_mass (p : ℕ) (q : Fin d → ℚ) (c : Fin d → State d → ℚ)
    (i : Fin d) (z : State d) (k : ℤ) :
    let A := attemptLaw (q i) (c i z) (1 / 2 ^ p)
    let J := ScalarBounds.attempts p
    let r := (A none).toReal
    (kernel p q c i z k).toReal =
      (∑ j ∈ Finset.range J, r ^ j) * (A (some k)).toReal +
        if k = (ScalarDomain.shifted (c i z)).mode then r ^ J else 0 := by
  rw [kernel_capped, capped_mass]
  by_cases he : k = (ScalarDomain.shifted (c i z)).mode <;> simp [PMF.pure_apply, he]

private theorem all_none (A : PMF (Option ℤ)) (n : ℕ) :
    GDD.Prob.eventProb (GDD.Prob.iidList A n) {List.replicate n none} =
      (A none).toReal ^ n := by
  simp [GDD.Prob.iidList_apply_toReal]

/-- Uniform bound on the actual series sampler's timeout term. The loss from
rounding is controlled on the event of an entire list of rejections. -/
theorem timeout_le {q δ : ℚ} (hq : 0 < q) (hδ : 0 < δ) (a : ℚ) :
    (attemptLaw q a δ none).toReal ^ scalarBudgetJ (scalarBudgetT δ) ≤ (δ : ℝ) / 2 := by
  let D := ScalarDomain.shifted a
  let b := scalarCeilWidth q
  let T := scalarBudgetT δ
  let J := scalarBudgetJ T
  let A := attemptLaw q a δ
  let B := idealScalarAttempt D hq b T
  have hJ : (0 : ℝ) < J := by exact_mod_cast scalarBudgetJ_pos (scalarBudgetT_pos δ)
  have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
  have htv : GDD.Prob.tvDist A B ≤ (δ : ℝ) / (4 * J) := by
    unfold A B attemptLaw
    rw [scalarAttemptRoll_map _ _ _ _ _ (fun k _ => (IntegerSampler.ticket_spec hq a _ k).1),
      idealScalarAttempt_eq]
    exact tvDist_scalarAttempt_le _ _ _ _ _ _ _ (by positivity)
      (fun k _ => (IntegerSampler.ticket_spec hq a _ k).2.trans (scalarBudgetCoinBits_error hδ))
  have herr := (GDD.Prob.eventProb_sub_le_tvDist (GDD.Prob.iidList A J)
    (GDD.Prob.iidList B J) {List.replicate J none}).trans (GDD.Prob.tvDist_iidList_le A B J)
  rw [all_none, all_none] at herr
  have hcost : (J : ℝ) * GDD.Prob.tvDist A B ≤ (δ : ℝ) / 4 := by
    exact (mul_le_mul_of_nonneg_left htv hJ.le).trans_eq (by field_simp)
  have ht : (B none).toReal ^ J ≤ (δ : ℝ) / 4 :=
    (idealScalarAttempt_timeout_le D hq (scalarCeilWidth_pos _) (scalarBudgetT_pos _)
      (scalarCeilWidth_bounds hq).2).trans (scalarBudgetT_tail hδ)
  change (A none).toReal ^ J ≤ _
  linarith only [herr, hcost, ht]

#print axioms zero_sum
#print axioms round_one
#print axioms coin_zero
#print axioms ticket_cutoff
#print axioms attemptLaw
#print axioms attempt_mass
#print axioms attempt_mode
#print axioms capped_mass
#print axioms kernel_capped
#print axioms all_none
#print axioms timeout_le

end CVPRelease.IntegerReverse
