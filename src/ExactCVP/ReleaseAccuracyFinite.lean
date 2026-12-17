import ExactCVP.ReleaseSupply

/-! # Explicit TV and small-rank checks with original-rank padding -/
namespace CVPRelease.Accuracy
open CVP.Parameters

variable {n m d j w : ℕ}

/-- Covers the complete error of the actual reader, not only its omitted tail. -/
theorem finite (hn : 4 ≤ n) (hm : m ≤ n) (d : ℕ) :
    (Front.arrivals m d (padding n) : ℝ) * error n ≤ 1/(2:ℝ)^padding n/16 := by
  have h := Depth.tv_le (C := 4) (k := 1) hn hm d
    (by have : (4:ℝ) ≤ n := by exact_mod_cast hn
        linarith) (by omega)
  rw [← Nat.cast_pow, Real.rpow_neg (by norm_num), Real.rpow_natCast,
    Real.rpow_neg (by norm_num), Real.rpow_natCast] at h
  rw [show Front.arrivals m d (padding n) = (2:ℕ)^(m-d+4*padding n) from rfl]
  simpa only [Nat.cast_pow, Nat.cast_ofNat, error, unit, pow_one,
    one_div, mul_assoc] using h

theorem reserve (hn : 4 ≤ n) (hm : m ≤ n) (hw : w ≤ n) :
    m + 5*w + 6 ≤ n^3 := by
  have h := Depth.cubic_bits hn hm hw (Nat.zero_le n) 0
  simp only [Nat.sub_zero, zero_add, mul_one] at h
  omega

theorem scheduled_rank (hj : 3 ≤ j)
    (fit : (2*(j+1)+1)*(j+1)+4 ≤ padding n) : 40 ≤ n := by
  have h : 40 ≤ (2*(j+1)+1)*(j+1)+4 := by nlinarith
  exact h.trans (fit.trans (Depth.padding_le_rank n))

theorem no_small_tree (hn : n ≤ 5) (hj : 3 ≤ j) :
    ¬ (2*(j+1)+1)*(j+1)+4 ≤ padding n := by
  intro fit
  have := scheduled_rank hj fit
  omega

end CVPRelease.Accuracy
