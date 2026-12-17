import ExactCVP.ReleaseVoteCount

/-!
# An elementary tail bound for majority

All sums are PMF sums in the extended nonnegative reals. We evaluate the
moment exactly by induction through `bind`, then bound the error indicator
pointwise. Conversion to real numbers is needed only for numerical inequalities.
-/

namespace CVPRelease.Vote

open scoped ENNReal

/-- Number of calls used for error target `1 / 2 ^ k`. -/
def repetitions (k : ℕ) : ℕ := 16 * (k + 1)

noncomputable section

variable {α β : Type*}

/-- Expectation of a nonnegative statistic over the entire PMF. -/
def mean (q : PMF α) (f : α → ℝ≥0∞) : ℝ≥0∞ := ∑' a, q a * f a

theorem mean_congr (q : PMF α) {f g : α → ℝ≥0∞}
    (h : ∀ a ∈ q.support, f a = g a) : mean q f = mean q g := by
  apply tsum_congr
  intro a
  by_cases ha : a ∈ q.support
  · rw [h a ha]
  · rw [(q.apply_eq_zero_iff a).mpr ha, zero_mul, zero_mul]

theorem mean_pure (a : α) (f : α → ℝ≥0∞) : mean (PMF.pure a) f = f a := by
  simp [mean]

theorem mean_bind (q : PMF α) (r : α → PMF β) (f : β → ℝ≥0∞) :
    mean (q.bind r) f = mean q (fun a => mean (r a) f) := by
  simp only [mean, PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left,
    mul_assoc]
  exact tsum_comm

theorem mean_map (q : PMF α) (g : α → β) (f : β → ℝ≥0∞) :
    mean (q.map g) f = mean q (fun a => f (g a)) := by
  rw [PMF.map, mean_bind]
  simp only [Function.comp_apply, mean_pure]

theorem mean_mul_right (q : PMF α) (f : α → ℝ≥0∞) (t : ℝ≥0∞) :
    mean q (fun a => f a * t) = mean q f * t := by
  simp only [mean, ← mul_assoc, ENNReal.tsum_mul_right]

theorem mean_mul_left (q : PMF α) (t : ℝ≥0∞) (f : α → ℝ≥0∞) :
    mean q (fun a => t * f a) = t * mean q f := by
  simp only [mean, mul_left_comm _ t, ENNReal.tsum_mul_left]

/-- Markov's inequality for any event on which the statistic is at least `t`. -/
theorem markov (q : PMF α) (f : α → ℝ≥0∞) (bad : Set α) (t : ℝ≥0∞)
    (h : ∀ a ∈ bad, t ≤ f a) : q.toOuterMeasure bad * t ≤ mean q f := by
  rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
  apply tsum_le_tsum
  intro a
  change bad.indicator q a * t ≤ q a * f a
  by_cases ha : a ∈ bad
  · rw [Set.indicator_of_mem ha]
    exact mul_le_mul_right (h a ha) _
  · rw [Set.indicator_of_notMem ha, zero_mul]
    exact zero_le

/-- A correct answer has weight one, a wrong answer has weight two. -/
theorem one_draw_factor (p : PMF Bool) (b : Bool) :
    mean p (fun a => 2 ^ (if a = b then 0 else 1 : ℕ)) = 1 + error p b := by
  rw [mean, tsum_fintype, Fintype.sum_bool]
  conv => rhs; lhs; rw [← success_add_error p b]
  cases b <;> norm_num [error] <;> ring

/-- Exact exponential moment. The subtraction in `numberWrong true` is
legitimate at every step by the support bound on the counter. -/
theorem mgf_eq (p : PMF Bool) (b : Bool) (L : ℕ) :
    mean (counts p L) (fun c => 2 ^ numberWrong b L c) = (1 + error p b) ^ L := by
  induction L with
  | zero => simp [counts, mean_pure, numberWrong]
  | succ L ih =>
    rw [counts, mean_bind, pow_succ, ← ih, ← mean_mul_right]
    apply mean_congr
    intro c hc
    rw [mean_map, ← one_draw_factor p b, ← mean_mul_left]
    simp only [numberWrong_addVote b _ (counts_le p L hc), pow_add]

theorem mgf_le {p : PMF Bool} {b : Bool} (he : error p b ≤ 1 / 3) (L : ℕ) :
    mean (counts p L) (fun c => 2 ^ numberWrong b L c) ≤ ((4 : ℝ≥0∞) / 3) ^ L := by
  rw [mgf_eq]
  apply pow_le_pow_left₀ (by positivity)
  refine (add_le_add (le_refl 1) he).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_div]

/-- A wrong strict majority, including a losing tie, needs at least
`⌈L/2⌉` wrong bits. This also covers zero trials. -/
theorem voteLaw_tail {p : PMF Bool} {b : Bool} (he : error p b ≤ 1 / 3) (L : ℕ) :
    error (voteLaw p L) b ≤ ((4 : ℝ≥0∞) / 3) ^ L / 2 ^ ((L + 1) / 2) := by
  rw [error_eq_event, voteLaw, PMF.toOuterMeasure_map_apply]
  apply (ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by finiteness))).mpr
  refine (markov _ _ _ _ ?_).trans (mgf_le he L)
  intro c hc
  exact pow_le_pow_right₀ (by norm_num) (wrong_of_majority_ne hc)

/-- Sixteen trials have moment-to-threshold ratio at most one half.
Group the powers into blocks to get the bound for any number of blocks. -/
theorem blocks_le (k : ℕ) :
    ((4 : ℝ≥0∞) / 3) ^ (16 * k) / 2 ^ ((16 * k + 1) / 2) ≤ 1 / 2 ^ k := by
  rw [show (16 * k + 1) / 2 = 8 * k by omega]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, pow_mul]
  simpa only [div_pow, one_pow] using
    pow_le_pow_left₀ (by positivity) (by norm_num : ((4 : ℝ) / 3) ^ 16 / 2 ^ 8 ≤ 1 / 2) k

theorem voteLaw_blocks {p : PMF Bool} {b : Bool} (he : error p b ≤ 1 / 3) (k : ℕ) :
    error (voteLaw p (16 * k)) b ≤ 1 / 2 ^ k :=
  (voteLaw_tail he _).trans (blocks_le k)

theorem voteLaw_error {p : PMF Bool} {b : Bool} (he : error p b ≤ 1 / 3) (k : ℕ) :
    error (voteLaw p (repetitions k)) b ≤ 1 / 2 ^ k := by
  refine (voteLaw_blocks he (k + 1)).trans ?_
  exact ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)) _

end

#print axioms repetitions
#print axioms mgf_eq
#print axioms voteLaw_error

end CVPRelease.Vote
