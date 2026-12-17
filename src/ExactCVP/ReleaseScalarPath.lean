import ExactCVP.ReleaseScalarPlan

/-! # What happens on every tape, including exceptional paths -/

namespace CVPRelease.Scalar

open GDD.Sampling G2.CVPBridge

/-- A change of length expression only. Every bit stays at its original position. -/
def reindex {m n : ℕ} (e : m = n) (x : Tape m) : Tape n := fun i => x (i.cast e.symm)

theorem Params.run_congr {p p' : Params} (e : p = p') (x : Tape p.bits) :
    p.run x = p'.run (reindex (congrArg Params.bits e) x) := by
  cases e
  rfl

/-- Pointwise identification with GDD's exact attempt, on the consecutive
index/coin pairs of the given tape. -/
theorem run_eq_firstAccepted (d : ScalarDomain) (q δ : ℚ) (x : Tape (tapeBits d q δ)) :
    let b := scalarCeilWidth q
    let T := scalarBudgetT δ
    let h := scalarBudgetCoinBits δ
    let a := scalarCutoffNumerator d q h (roundedCoin h)
    let us := blocks (unpack (scalarIndexBits d b T) h) (scalarBudgetJ T)
      (reindex (tapeBits_eq d q δ) x)
    run d q δ x = firstAccepted (scalarAttemptBits d b T h a) d.mode us := by
  exact (Params.run_congr (parameters_eq d q δ) x).trans (Params.run_eq _ _)

theorem attempt_none_iff (d : ScalarDomain) (b T h : ℕ) (a : ℤ → ℕ)
    (u : Roll (scalarIndexBits d b T) h) :
    scalarAttemptBits d b T h a u = none ↔ scalarWindowCount d b T ≤ u.1.val ∨
      a (scalarWindowValue d b T u.1.val) ≤ u.2.val :=
  Params.rejected_iff ⟨0, h, scalarWindowCount d b T, scalarWindowValue d b T, d.mode, a⟩ u

theorem attempt_some_iff (d : ScalarDomain) (b T h : ℕ) (a : ℤ → ℕ)
    (u : Roll (scalarIndexBits d b T) h) (k : ℤ) :
    scalarAttemptBits d b T h a u = some k ↔ u.1.val < scalarWindowCount d b T ∧
      k = scalarWindowValue d b T u.1.val ∧ u.2.val < a k :=
  Params.accepted_iff ⟨0, h, scalarWindowCount d b T, scalarWindowValue d b T, d.mode, a⟩ u k

/-- An invalid index always fails, even for a coin that accepts with certainty. -/
theorem invalid_index (d : ScalarDomain) (b T h : ℕ) (a : ℤ → ℕ)
    (u : Roll (scalarIndexBits d b T) h) (hi : scalarWindowCount d b T ≤ u.1.val) :
    scalarAttemptBits d b T h a u = none :=
  (attempt_none_iff d b T h a u).mpr (.inl hi)

/-- On exhaustion all slots were attempted and the specified mode is returned. -/
theorem run_timeout (d : ScalarDomain) (q δ : ℚ) (x : Tape (tapeBits d q δ)) :
    let b := scalarCeilWidth q
    let T := scalarBudgetT δ
    let h := scalarBudgetCoinBits δ
    let a := scalarCutoffNumerator d q h (roundedCoin h)
    let us := blocks (unpack (scalarIndexBits d b T) h) (scalarBudgetJ T)
      (reindex (tapeBits_eq d q δ) x)
    (∀ u ∈ us, scalarAttemptBits d b T h a u = none) →
      run d q δ x = (scalarBudgetJ T, d.mode) := by
  dsimp only
  intro hfail
  rw [run_eq_firstAccepted, exhausted _ _ _ hfail, blocks_length]

/-- Every failed prefix (including invalid words) is charged once per slot.
The tail following the first successful pair is arbitrary. -/
theorem run_success (d : ScalarDomain) (q δ : ℚ) (x : Tape (tapeBits d q δ)) :
    let b := scalarCeilWidth q
    let T := scalarBudgetT δ
    let h := scalarBudgetCoinBits δ
    let a := scalarCutoffNumerator d q h (roundedCoin h)
    let us := blocks (unpack (scalarIndexBits d b T) h) (scalarBudgetJ T)
      (reindex (tapeBits_eq d q δ) x)
    ∀ p u t k, us = p ++ u :: t →
      (∀ v ∈ p, scalarAttemptBits d b T h a v = none) →
      scalarAttemptBits d b T h a u = some k →
      run d q δ x = (p.length + 1, k) := by
  dsimp only
  intro p u t k he hp hu
  rw [run_eq_firstAccepted, he]
  exact first_success _ _ _ _ _ _ hp hu

private theorem count_pos {α : Type} (a : α → Option ℤ) (z : ℤ) (us : List α)
    (hu : 0 < us.length) : 0 < (firstAccepted a z us).1 := by
  cases us with
  | nil => simp at hu
  | cons u us =>
    rw [firstAccepted_cons_eq]
    cases a u <;> exact Nat.succ_pos _

/-- No distributional premise. Even a tape consisting entirely of rejected
pairs satisfies both the attempt cap and membership in the legal window. -/
theorem program_path (d : ScalarDomain) (q δ : ℚ) (x : Tape (tapeBits d q δ)) :
    0 < (run d q δ x).1 ∧ (run d q δ x).1 ≤ scalarBudgetJ (scalarBudgetT δ) ∧
      program d q δ x ∈ scalarWindow d (scalarCeilWidth q) (scalarBudgetT δ) := by
  rw [program, run_eq_firstAccepted]
  refine ⟨count_pos _ _ _ ?_, scalarSampler_path d q δ _ _ _ ?_⟩
  · rw [blocks_length]
    exact scalarBudgetJ_pos (scalarBudgetT_pos δ)
  · exact le_of_eq (blocks_length _ _ _)

/-- The actual integer endpoints are inclusive, with zero excluded when required. -/
theorem program_endpoints (d : ScalarDomain) (q δ : ℚ) (x : Tape (tapeBits d q δ)) :
    let R := scalarRadius (scalarCeilWidth q) (scalarBudgetT δ)
    let k := program d q δ x
    d.legal k ∧ ⌈d.center - (R : ℚ)⌉ ≤ k ∧ k ≤ ⌊d.center + (R : ℚ)⌋ :=
  (program_path d q δ x).2.2

theorem program_ne_zero (q δ : ℚ) (x : Tape (tapeBits .centeredNonzero q δ)) :
    program .centeredNonzero q δ x ≠ 0 :=
  (program_endpoints .centeredNonzero q δ x).1

/-- Attempted slots occupy at most the reserved number of bits. This does not
measure the cost of evaluating an attempt. -/
theorem attempted_bits_le (d : ScalarDomain) (q δ : ℚ) (x : Tape (tapeBits d q δ)) :
    (run d q δ x).1 *
      (scalarIndexBits d (scalarCeilWidth q) (scalarBudgetT δ) + scalarBudgetCoinBits δ) ≤
        tapeBits d q δ := by
  exact (Nat.mul_le_mul_right _ (program_path d q δ x).2.1).trans_eq (tapeBits_eq d q δ).symm

/-- Both integer endpoints are addressed directly, even in the punctured window. -/
theorem value_endpoints (d : ScalarDomain) (b T : ℕ) (hb : 0 < b) (hT : 0 < T) :
    0 < count d b T ∧ value d b T 0 = lo d b T ∧
      value d b T (count d b T - 1) = hi d b T := by
  rw [count_eq, value_eq, lo_eq, hi_eq]
  have hp := scalarWindowIndex_lt (scalarMode_mem_window d hb hT)
  cases d with
  | shifted c =>
    simp only [scalarWindowCount, scalarWindowValue] at hp ⊢
    omega
  | centeredNonzero =>
    simp only [scalarWindowCount, scalarWindowValue, scalarWindowLo_nonzero,
      scalarWindowHi_nonzero] at hp ⊢
    split_ifs <;> omega

/-- A numerator of zero never accepts, including at a zero coin word. -/
theorem attempt_zero (d : ScalarDomain) (b T h : ℕ) (a : ℤ → ℕ)
    (u : Roll (scalarIndexBits d b T) h) (ha : a (scalarWindowValue d b T u.1.val) = 0) :
    scalarAttemptBits d b T h a u = none :=
  (attempt_none_iff d b T h a u).mpr (.inr (ha.trans_le (Nat.zero_le _)))

/-- A full numerator accepts every coin word exactly when the index is valid. -/
theorem attempt_full (d : ScalarDomain) (b T h : ℕ) (a : ℤ → ℕ)
    (u : Roll (scalarIndexBits d b T) h) (ha : a (scalarWindowValue d b T u.1.val) = 2 ^ h) :
    scalarAttemptBits d b T h a u = some (scalarWindowValue d b T u.1.val) ↔
      u.1.val < scalarWindowCount d b T := by
  rw [attempt_some_iff, ha]
  exact ⟨And.left, fun hi => ⟨hi, rfl, u.2.isLt⟩⟩

theorem numerator_le (d : ScalarDomain) {q : ℚ} (hq : 0 < q) (h : ℕ)
    (k : ℤ) (hk : d.legal k) : numerator d q h k ≤ 2 ^ h := by
  rw [numerator_eq, scalarCutoffNumerator]
  split
  · exact Nat.zero_le _
  · exact (roundedCoin_spec h (scalarRelativeExponent_nonneg d hq hk)).1

theorem numerator_cutoff (d : ScalarDomain) (q : ℚ) (h : ℕ) (k : ℤ)
    (hx : (h : ℚ) ≤ scalarRelativeExponent d q k) : numerator d q h k = 0 := by
  rw [numerator_eq, scalarCutoffNumerator, ite_eq_left hx]

theorem word_false (n : ℕ) : (word (n := n) (fun _ => false)).val = 0 := by
  rw [word_eq_ticket]
  change Pilot.B.pack (List.ofFn fun _ : Fin n => false) = 0
  rw [List.ofFn_const]
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ', Draw.pack_snoc, ih]; rfl

theorem word_true (n : ℕ) : (word (n := n) (fun _ => true)).val + 1 = 2 ^ n := by
  rw [word_eq_ticket]
  change Pilot.B.pack (List.ofFn fun _ : Fin n => true) + 1 = 2 ^ n
  rw [List.ofFn_const]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ', Draw.pack_snoc, Bool.toNat_true, pow_succ, ← ih]
    omega

/-- The all-ones tape is an explicit timeout witness whenever any index is invalid. -/
theorem run_ones_of_excess (d : ScalarDomain) (q δ : ℚ)
    (he : scalarWindowCount d (scalarCeilWidth q) (scalarBudgetT δ) <
      2 ^ scalarIndexBits d (scalarCeilWidth q) (scalarBudgetT δ)) :
    run d q δ (fun _ => true) = (scalarBudgetJ (scalarBudgetT δ), d.mode) := by
  apply run_timeout
  intro u hu
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
  apply invalid_index
  rw [← word_true] at he
  exact Nat.le_of_lt_succ he

/-- On a zero tape each candidate is the first window integer. At or beyond
the cutoff even the smallest coin fails, so the modal fallback is mandatory. -/
theorem run_zeros_of_cutoff (d : ScalarDomain) (q δ : ℚ)
    (hc : (scalarBudgetCoinBits δ : ℚ) ≤ scalarRelativeExponent d q
      (scalarWindowValue d (scalarCeilWidth q) (scalarBudgetT δ) 0)) :
    run d q δ (fun _ => false) = (scalarBudgetJ (scalarBudgetT δ), d.mode) := by
  apply run_timeout
  intro u hu
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
  apply attempt_zero
  change scalarCutoffNumerator d q _ _ (scalarWindowValue d _ _
    (word (n := scalarIndexBits d (scalarCeilWidth q) (scalarBudgetT δ)) (fun _ => false)).val) = 0
  rw [word_false, scalarCutoffNumerator, ite_eq_left hc]

/-- At relative exponent zero the smallest coin word succeeds at every
positive precision. This covers both ties for the nearest integer. -/
theorem numerator_pos_of_zero (d : ScalarDomain) (q : ℚ) {h : ℕ} (hh : 0 < h)
    (k : ℤ) (hx : scalarRelativeExponent d q k = 0) : 0 < numerator d q h k := by
  have hp : (0 : ℚ) < h := by exact_mod_cast hh
  rw [numerator_eq, scalarCutoffNumerator, hx, ite_eq_right (not_le.mpr hp)]
  by_contra! hz
  have hr := (roundedCoin_spec h (x := 0) (le_refl _)).2
  rw [Nat.eq_zero_of_le_zero hz] at hr
  have hl : (1 : ℝ) ≤ (1 / 2 : ℝ) ^ h := by simpa using hr
  exact (pow_lt_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hh.ne').not_ge hl

private theorem first_block {α : Type} {w : ℕ} (f : Tape w → α)
    (a : α → Option ℤ) (z : ℤ) (n : ℕ) (x : Tape (n * w)) (hn : 0 < n) (k : ℤ)
    (ha : a (f (chunk x ⟨0, hn⟩)) = some k) :
    firstAccepted a z (blocks f n x) = (1, k) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [blocks, List.ofFn_succ, firstAccepted_cons_eq]
    simp only [show a (f (chunk x (0 : Fin (n + 1)))) = some k from ha]

/-- A first-slot success fixes the result without evaluating later slots. -/
theorem Params.run_first (p : Params) (x : Tape p.bits) (hp : 0 < p.limit) (k : ℤ)
    (hu : p.attempt (unpack p.indexBits p.h (chunk x (⟨0, hp⟩ : Fin p.limit))) = some k) :
    p.run x = (1, k) := by
  rw [Params.run_eq]
  exact first_block _ _ _ _ _ hp _ hu

end CVPRelease.Scalar
