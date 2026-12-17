import ExactCVP.NetIsolation

/-! # Dyadic ranges for a nonzero lattice point

The two logarithms here select witnesses in the proof. The sampler only
needs the common upper bound `H` and draws both indices independently.
-/

open GDD.Lattice GDD.External GDD.External.SD16 CVPRelease.Net

namespace CVPRelease.Range

/-- Number of equally likely outcomes of a padded bin draw. -/
def binCount (H : ℕ) : ℕ := Nat.pow 2 (Nat.clog 2 (H + 1))

theorem binCount_eq (H : ℕ) : binCount H = 2 ^ Nat.clog 2 (H + 1) := rfl

theorem lt_binCount {k H : ℕ} (hk : k ≤ H) : k < binCount H :=
  (Nat.lt_succ_of_le hk).trans_le (Nat.le_pow_clog (by decide : 1 < 2) (H + 1))

theorem binCount_pos (H : ℕ) : 0 < binCount H := lt_binCount (Nat.zero_le H)

/-- Rounding the number of bins up to a power of two costs less than a factor of two. -/
theorem binCount_lt_twice (H : ℕ) : binCount H < 2 * (H + 1) := by
  by_cases h : H = 0
  · subst H
    decide
  have hH : 1 < H + 1 := by omega
  have hpos := Nat.clog_pos (by decide : 1 < 2) hH
  have hpred := Nat.pow_pred_clog_lt_self 2 hH
  calc
    binCount H = 2 * 2 ^ (Nat.clog 2 (H + 1)).pred := by
      rw [binCount_eq, ← pow_succ']
      exact congrArg (fun k : ℕ => (2 : ℕ) ^ k) (Nat.succ_pred_eq_of_pos hpos).symm
    _ < _ := Nat.mul_lt_mul_of_pos_left hpred (by decide)

/-- The first draw is shifted by 16. The second draw is used without a shift. -/
structure GoodBins (H A N i j : ℕ) : Prop where
  min_i : 16 ≤ i
  max_i : i ≤ H + 16
  max_j : j ≤ H
  min_abs : 2 ^ j ≤ A
  max_abs : A < 2 ^ (j + 1)
  min_modulus : 32768 * N ≤ 2 ^ i
  max_modulus : 2 * 2 ^ i ≤ 131072 * N

/-- The lower dyadic endpoint for `N` is multiplied by 65536. This also
handles exact powers of two, when the upper modulus bound is tight. -/
theorem log_bins {H A N : ℕ} (ha : 0 < A) (hN : 0 < N) (h : N * A ≤ 2 ^ H) :
    GoodBins H A N (Nat.log 2 N + 16) (Nat.log 2 A) := by
  have log_le {m : ℕ} (hm : m ≤ 2 ^ H) : Nat.log 2 m ≤ H :=
    (Nat.log_mono_right hm).trans_eq (Nat.log_pow (by decide) H)
  have hA' := log_le ((Nat.le_mul_of_pos_left A hN).trans h)
  have hN' := log_le ((Nat.le_mul_of_pos_right N ha).trans h)
  refine ⟨by omega, Nat.add_le_add_right hN' _, hA', Nat.pow_log_le_self 2 ha.ne',
    Nat.lt_pow_succ_log_self (by decide) A, ?_, ?_⟩
  · have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
    rw [pow_succ] at hu
    rw [pow_add, show (2 : ℕ) ^ 16 = 65536 by decide]
    omega
  · have hl := Nat.pow_log_le_self 2 hN.ne'
    rw [pow_add, show (2 : ℕ) ^ 16 = 65536 by decide]
    omega

variable {n : ℕ} (B : Basis n) {x : E n}

/-- Signed multiple relative to the primitive direction with positive first
nonzero coordinate. This quantity is used only to analyze a target point. -/
noncomputable def multiplier (hx : x ∈ B.points) (h0 : x ≠ 0) : ℤ :=
  (primitiveCore_factor B hx h0).choose

theorem multiplier_spec (hx : x ∈ B.points) (h0 : x ≠ 0) :
    multiplier B hx h0 ≠ 0 ∧
      x = multiplier B hx h0 • B.point (primitiveCore B x hx h0).val :=
  (primitiveCore_factor B hx h0).choose_spec

/-- Radius at which the target primitive direction must be isolated. -/
noncomputable def coreRadius (hx : x ∈ B.points) (h0 : x ≠ 0) : ℝ :=
  ‖B.point (primitiveCore B x hx h0).val‖

theorem firstMinimum_le_coreRadius (hx : x ∈ B.points) (h0 : x ≠ 0) :
    firstMinimum B.points ≤ coreRadius B hx h0 :=
  GFH.firstMinimum_le_norm (B.point_mem _) ((point_ne_zero_iff B _).mpr
    (primitive_ne_zero (primitiveCore B x hx h0).property.1))

theorem norm_factor (hx : x ∈ B.points) (h0 : x ≠ 0) :
    ((multiplier B hx h0).natAbs : ℝ) * coreRadius B hx h0 = ‖x‖ := by
  rw [Nat.cast_natAbs, Int.cast_abs, coreRadius, ← norm_point_zsmul, point_zsmul]
  exact congrArg norm (multiplier_spec B hx h0).2.symm

theorem point_count (hn : 1 ≤ n) (hx : x ∈ B.points) (h0 : x ≠ 0) :
    need B (coreRadius B hx h0) * (multiplier B hx h0).natAbs ≤ withinCount B x :=
  both_count B hn (firstMinimum_le_coreRadius B hx h0) _ x (norm_factor B hx h0).le

/-- The origin is counted, so the reciprocal count has a positive denominator. -/
theorem withinCount_pos (x : E n) : 0 < withinCount B x := by
  unfold withinCount
  apply Finset.card_pos.mpr
  refine ⟨0, (Set.Finite.mem_toFinset _).mpr ⟨?_, B.points.zero_mem⟩⟩
  simpa only [Metric.mem_closedBall, dist_self] using norm_nonneg x

/-- Every common count bound supplies both dyadic witnesses, with no guesses
about the length, multiplicity or direction count among the hypotheses. -/
theorem exists_bins (hn : 1 ≤ n) (hx : x ∈ B.points) (h0 : x ≠ 0)
    (H : ℕ) (hH : withinCount B x ≤ 2 ^ H) :
    ∃ i j, GoodBins H (multiplier B hx h0).natAbs (need B (coreRadius B hx h0)) i j := by
  have ha := Int.natAbs_pos.mpr (multiplier_spec B hx h0).1
  have hN : 0 < need B (coreRadius B hx h0) :=
    (directionCount_pos B hn (firstMinimum_le_coreRadius B hx h0)).trans_le (le_max_left ..)
  exact ⟨_, _, log_bins ha hN ((point_count B hn hx h0).trans hH)⟩

/-- Factorization and all interval endpoints in one statement. -/
theorem point_range (hn : 1 ≤ n) (hx : x ∈ B.points) (h0 : x ≠ 0)
    (H : ℕ) (hH : withinCount B x ≤ 2 ^ H) :
    let y := primitiveCore B x hx h0
    let a := multiplier B hx h0
    a ≠ 0 ∧ x = a • B.point y.val ∧
      ∃ j ≤ H, ∃ i ∈ Finset.Icc 16 (H + 16),
        a.natAbs ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)) ∧
        32768 * need B ‖B.point y.val‖ ≤ 2 ^ i ∧
        2 * 2 ^ i ≤ 131072 * need B ‖B.point y.val‖ := by
  obtain ⟨ha, he⟩ := multiplier_spec B hx h0
  obtain ⟨i, j, h⟩ := exists_bins B hn hx h0 H hH
  exact ⟨ha, he, j, h.max_j, i, Finset.mem_Icc.mpr ⟨h.min_i, h.max_i⟩,
    Finset.mem_Ico.mpr ⟨h.min_abs, h.max_abs⟩, h.min_modulus, h.max_modulus⟩

/-- Packing includes the origin and the whole boundary of the closed ball.
The same exponent `n * b` works simultaneously for every target of norm at most `U`. -/
theorem withinCount_packing {U ell : ℝ} {b : ℕ}
    (hell : 0 < ell) (hmin : ell ≤ firstMinimum B.points)
    (hb : 1 + 2 * U / ell ≤ (2 : ℝ) ^ b) :
    ∀ x : E n, ‖x‖ ≤ U → withinCount B x ≤ 2 ^ (n * b) := by
  intro x hx
  have hU := (norm_nonneg x).trans hx
  let S := (GFH.lattice_closedBall_finite B.points ‖x‖).toFinset
  have mem (v : E n) (hv : v ∈ S) : ‖v‖ ≤ ‖x‖ ∧ v ∈ B.points := by
    obtain ⟨hd, hm⟩ := (Set.Finite.mem_toFinset _).mp hv
    exact ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hd, hm⟩
  have hpack := GFH.separated_card_le S hell hU (fun v hv => (mem v hv).1.trans hx)
    (fun v hv w hw hne => by
      rw [dist_eq_norm]
      exact hmin.trans (GFH.firstMinimum_le_norm
        (B.points.sub_mem (mem v hv).2 (mem w hw).2) (sub_ne_zero.mpr hne)))
  have hpow : (S.card : ℝ) ≤ (2 : ℝ) ^ (n * b) := by
    rw [Nat.mul_comm, pow_mul]
    exact hpack.trans (pow_le_pow_left₀ (by positivity) hb _)
  change S.card ≤ _
  exact_mod_cast hpow

end CVPRelease.Range
