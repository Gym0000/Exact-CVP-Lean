import ExactCVP.ReleaseAtanExact

/-!
# The lower Machin endpoint

The two loops stop on opposite parities. The supplied rational interval and
its width give the real error, including at precision zero.
-/

namespace CVPRelease.AtanProof

open Series GDD.External.Pi

theorem piRatio_den_pos (j : ℕ) : 0 < (piRatio j).2 := by
  exact mul_pos (atan_den_pos (c := 5) (by decide) (2 * (j + 1)))
    (atan_den_pos (c := 239) (by decide) (2 * (j + 1) + 1))

private theorem combine_value (a b : Atan) (ha : 0 < a.den) (hb : 0 < b.den) :
    ((16 * a.num * b.den - 4 * b.num * a.den : ℤ) : ℚ) / ↑(a.den * b.den) =
      16 * ((a.num : ℚ) / a.den) - 4 * ((b.num : ℚ) / b.den) := by
  have ha' : (a.den : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b.den : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [← mul_div_assoc, ← mul_div_assoc, div_sub_div _ _ ha' hb',
    mul_comm (a.den : ℚ) (4 * (b.num : ℚ))]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat]

/-- The exact lower endpoint, with both casts taken before division. -/
theorem piRatio_value (j : ℕ) :
    ((piRatio j).1 : ℚ) / (piRatio j).2 = lo j := by
  let k := 2 * (j + 1)
  have h := combine_value (atan 5 k) (atan 239 (k + 1))
    (atan_den_pos (by decide) _) (atan_den_pos (by decide) _)
  rw [atan_value (c := 5) (by decide), atan_value (c := 239) (by decide)] at h
  simp only [Int.cast_ofNat] at h
  exact h

theorem piRatio_real (j : ℕ) :
    ((piRatio j).1 : ℝ) / (piRatio j).2 = (lo j : ℝ) := by
  rw [← piRatio_value, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]

/-- One-sided error in a form that can be used without absolute values. -/
theorem piRatio_gap (j : ℕ) :
    0 ≤ Real.pi - ((piRatio j).1 : ℝ) / (piRatio j).2 ∧
      Real.pi - ((piRatio j).1 : ℝ) / (piRatio j).2 ≤ (1 / 2 : ℝ) ^ j := by
  rw [piRatio_real]
  obtain ⟨hl, hu⟩ := machin_bounds j
  have hw : (hi j : ℝ) - (lo j : ℝ) ≤ (1 / 2 : ℝ) ^ j := by
    have h := (Rat.cast_le (K := ℝ)).mpr (machin_width_le j)
    simpa only [Rat.cast_sub, Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
  exact ⟨sub_nonneg.mpr hl, (sub_le_sub hu le_rfl).trans hw⟩

/-- Even at precision zero the width is at most one, so the lower endpoint is positive. -/
theorem piRatio_bounds (j : ℕ) :
    0 < ((piRatio j).1 : ℝ) / (piRatio j).2 ∧
      ((piRatio j).1 : ℝ) / (piRatio j).2 ≤ Real.pi := by
  obtain ⟨hl, hu⟩ := piRatio_gap j
  have h : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact ⟨by linarith only [hu, h, Real.pi_gt_three], sub_nonneg.mp hl⟩

theorem piRatio_num_pos (j : ℕ) : 0 < (piRatio j).1 := by
  have hd : (0 : ℝ) < (piRatio j).2 := by exact_mod_cast piRatio_den_pos j
  have hn := (div_pos_iff_of_pos_right hd).mp (piRatio_bounds j).1
  exact_mod_cast hn

theorem piRatio_error (j : ℕ) :
    |((piRatio j).1 : ℝ) / (piRatio j).2 - Real.pi| ≤ (1 / 2 : ℝ) ^ j := by
  rw [abs_sub_comm, abs_of_nonneg (piRatio_gap j).1]
  exact (piRatio_gap j).2

end CVPRelease.AtanProof
