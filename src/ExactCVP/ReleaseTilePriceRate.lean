import ExactCVP.ReleaseTilePriceWidth

/-!
# A uniform price for all signed tasks with bounded edges

The maximum ranges over integer heights. In particular, the time function
is never compared at two different sides. Only the factor multiplying the
original side is raised to a whole cubic power.
-/

namespace CVPRelease.TilePrice

open CVP.Checks.AVW.Minimum Truncate

variable {N w h H K : ℕ} {β : Type*} {T : ℕ → ℕ} {δ θ : ℝ}

/-- Price every possible query at the full vote count and the time bound
for its padded side. This is `Task.fee` with the height made explicit. -/
def feeAt (T : ℕ → ℕ) (N h : ℕ) : ℕ :=
  28 * h * Vote.repetitions (Signed.precision h) * T (padSize N h)

/-- Integer price shared across all tasks of side `N` and height at most `H`.
It uses neither real exponentiation nor a monotonicity hypothesis on `T`. -/
def blockFee (T : ℕ → ℕ) (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | h + 1 => max (blockFee T N h) (feeAt T N (h + 1))

/-- Polynomial upper bound for the number of original executions, with all
sixteen votes per unit of precision and the additional unit included. -/
def callBound (H : ℕ) : ℕ := 28 * H * (16 * (H + 12))

/-- The coefficient depends only on the solver constant and two bit lengths. -/
def coefficient (K w s : ℕ) : ℕ :=
  callBound (heightBound w s) * (K * Nat.pow (dilation w) 3)

theorem repetitions_eq (h : ℕ) :
    Vote.repetitions (Signed.precision h) = 16 * (h.log2 + 13) := rfl

theorem calls_le (hh : h ≤ H) :
    28 * h * Vote.repetitions (Signed.precision h) ≤ callBound H := by
  by_cases hz : h = 0
  · simp [hz]
  have lt : h.log2 < h := by rw [Nat.log2_eq_log_two]; exact Nat.log_lt_self _ hz
  rw [repetitions_eq, callBound]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 28 hh) (Nat.mul_le_mul_left 16 (by omega))

theorem feeAt_le_blockFee (T : ℕ → ℕ) (N : ℕ) (hh : h ≤ H) :
    feeAt T N h ≤ blockFee T N H := by
  induction H with
  | zero =>
    have : h = 0 := Nat.eq_zero_of_le_zero hh
    simp [this, feeAt, blockFee]
  | succ H ih =>
    rw [blockFee]
    rcases Nat.eq_or_lt_of_le hh with rfl | lt
    · exact le_max_right _ _
    · exact (ih (Nat.le_of_lt_succ lt)).trans (le_max_left _ _)

/-- The maximum is attained, including at cap zero. This allows any uniform
rate for a single height to pass directly to the integer price. -/
theorem blockFee_attained (T : ℕ → ℕ) (N H : ℕ) :
    ∃ h ≤ H, blockFee T N H = feeAt T N h := by
  induction H with
  | zero => exact ⟨0, le_rfl, by simp [blockFee, feeAt]⟩
  | succ H ih =>
    rw [blockFee]
    rcases le_total (blockFee T N H) (feeAt T N (H + 1)) with le | le
    · exact ⟨H + 1, le_rfl, max_eq_right le⟩
    · obtain ⟨h, hh, eq⟩ := ih
      exact ⟨h, Nat.le_succ_of_le hh, (max_eq_left le).trans eq⟩

theorem task_fee_le_blockFee (T : ℕ → ℕ) {j : Task N β} (hw : TaskWidth w j) :
    j.fee T ≤ blockFee T N (heightBound w N.size) :=
  feeAt_le_blockFee T N (task_height_le hw)

/-- First weaken the saving at the actual query side, where the base is
at least two. This works even for a negative original exponent. -/
theorem padded_rate (rate : ∀ p : ℕ, 2 ≤ p → (T p : ℝ) ≤ K * (p : ℝ) ^ (3 - δ))
    (hθ : 0 < θ) (hle : θ ≤ min δ 1) (hN : 0 < N) (hh : h ≤ heightBound w N.size) :
    (T (padSize N h) : ℝ) ≤ (K * dilation w ^ 3 : ℕ) * (N : ℝ) ^ (3 - θ) := by
  have hp := (padSize_spec N h).2.1
  have hp1 : (1 : ℝ) ≤ padSize N h := by exact_mod_cast (by omega : 1 ≤ padSize N h)
  have hd1 : (1 : ℝ) ≤ dilation w := by
    exact_mod_cast (by unfold dilation; omega : 1 ≤ dilation w)
  have hp' : (padSize N h : ℝ) ≤ (dilation w : ℝ) * N := by
    exact_mod_cast (padSize_lt hN hh).le
  obtain ⟨hδ, h1⟩ := le_min_iff.mp hle
  have hd : (dilation w : ℝ) ^ (3 - θ) ≤ (dilation w : ℝ) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hd1
    norm_num
    exact hθ.le
  calc
    _ ≤ (K : ℝ) * (padSize N h : ℝ) ^ (3 - δ) := rate _ hp
    _ ≤ (K : ℝ) * (padSize N h : ℝ) ^ (3 - θ) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hp1 (sub_le_sub_left hδ 3)) (by positivity)
    _ ≤ (K : ℝ) * ((dilation w : ℝ) * N) ^ (3 - θ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hp' (by linarith))
        (by positivity)
    _ ≤ _ := by
      rw [Real.mul_rpow (by positivity) (by positivity), Nat.cast_mul, Nat.cast_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (by positivity))
        (by positivity)

theorem feeAt_rate (rate : ∀ p : ℕ, 2 ≤ p → (T p : ℝ) ≤ K * (p : ℝ) ^ (3 - δ))
    (hθ : 0 < θ) (hle : θ ≤ min δ 1) (hN : 0 < N) (hh : h ≤ heightBound w N.size) :
    (feeAt T N h : ℝ) ≤ coefficient K w N.size * (N : ℝ) ^ (3 - θ) := by
  rw [feeAt, coefficient, Nat.cast_mul, Nat.cast_mul (callBound _),
    mul_assoc (↑(callBound _) : ℝ)]
  exact mul_le_mul (Nat.cast_le.mpr (calls_le hh)) (padded_rate rate hθ hle hN hh)
    (by positivity) (by positivity)

/-- A bound for the common integer fee, with no reference to a task, draw,
or particular signed solver execution. -/
theorem blockFee_rate (rate : ∀ p : ℕ, 2 ≤ p → (T p : ℝ) ≤ K * (p : ℝ) ^ (3 - δ))
    (hθ : 0 < θ) (hle : θ ≤ min δ 1) (hN : 0 < N) (w : ℕ) :
    (blockFee T N (heightBound w N.size) : ℝ) ≤
      coefficient K w N.size * (N : ℝ) ^ (3 - θ) := by
  obtain ⟨h, hh, eq⟩ := blockFee_attained T N (heightBound w N.size)
  rw [eq]
  exact feeAt_rate rate hθ hle hN hh

/-- The signed trial's fee, including all repetitions on the padded side.
There is no restriction on the ratio of the edge width to the side. -/
theorem task_fee_rate (rate : ∀ p : ℕ, 2 ≤ p → (T p : ℝ) ≤ K * (p : ℝ) ^ (3 - δ))
    (hθ : 0 < θ) (hle : θ ≤ min δ 1) (hN : 0 < N) {j : Task N β} (hw : TaskWidth w j) :
    (j.fee T : ℝ) ≤ coefficient K w N.size * (N : ℝ) ^ (3 - θ) :=
  (Nat.cast_le.mpr (task_fee_le_blockFee T hw)).trans (blockFee_rate rate hθ hle hN w)

#print axioms feeAt
#print axioms blockFee
#print axioms callBound
#print axioms coefficient
#print axioms repetitions_eq
#print axioms calls_le
#print axioms feeAt_le_blockFee
#print axioms blockFee_attained
#print axioms task_fee_le_blockFee
#print axioms padded_rate
#print axioms feeAt_rate
#print axioms blockFee_rate
#print axioms task_fee_rate

end CVPRelease.TilePrice
