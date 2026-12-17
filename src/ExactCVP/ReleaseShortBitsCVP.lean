import ExactCVP.ReleaseShortBitsSVP

/-!
# Nearest replies, including rank zero

The zero tuple bounds the optimal residual by the target norm. The triangle
inequality then bounds the image of every minimizing tuple by twice that
norm. The target is already present in the CVP input.
-/

namespace CVPRelease.ShortBits

open Spec CVP.FixedMoves

variable {m n u : ℕ} (A : Basis m n) (t : Fin m → ℚ)

/-- Total unsigned numerator width of the target. -/
def targetBits : ℕ := sumNat fun i => width (t i).num.natAbs

theorem targetBits_eq : targetBits t = ∑ i, (t i).num.natAbs.size := by
  simp only [targetBits, sumNat_eq, width_eq]

theorem cvp_length_eq :
    (cvpBits A t).length = (svpBits A).length +
      (2 * (targetBits t + ∑ i, (t i).den.size) + 4 * m) := by
  rw [Wire.cvpBits_length, Wire.svpBits_length]
  simp only [targetBits_eq, Wire.fractionLength_eq, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

theorem svp_length_le_cvp : (svpBits A).length ≤ (cvpBits A t).length := by
  rw [cvp_length_eq]
  exact Nat.le_add_right _ _

theorem point_zero : point A 0 = 0 := by
  have h := point_sub A 0 0
  rwa [sub_zero, sub_self] at h

/-- Comparison with the zero tuple works without any rank restriction. -/
theorem nearest_norm_le_twice {z : Coeff n} (hz : Nearest A t z) :
    ‖point A z‖ ≤ 2 * ‖(WithLp.toLp 2 fun i => (t i : ℝ) : Ambient m)‖ := by
  let v : Ambient m := WithLp.toLp 2 fun i => (t i : ℝ)
  have h := residual_le_of_squared A (hz 0)
  change ‖point A z - v‖ ≤ ‖point A 0 - v‖ at h
  rw [point_zero, zero_sub, norm_neg] at h
  calc
    ‖point A z‖ = ‖point A z - v + v‖ := by rw [sub_add_cancel]
    _ ≤ ‖point A z - v‖ + ‖v‖ := norm_add_le _ _
    _ ≤ 2 * ‖v‖ := by rw [two_mul]; exact add_le_add_left h _

/-- If the caller has a separate target norm estimate, the basis wire
length alone pays for the rest of the coefficient bound. -/
theorem nearest_size_of_target_norm (hA : LinearIndependent ℚ A.col) {z : Coeff n}
    (hz : Nearest A t z)
    (ht : ‖(WithLp.toLp 2 fun i => (t i : ℝ) : Ambient m)‖ ≤ (2 : ℝ) ^ u) (j : Fin n) :
    (z j).natAbs.size ≤ (svpBits A).length / 2 + (u + 1) := by
  apply point_size_le A hA _ j
  rw [pow_succ']
  exact (nearest_norm_le_twice A t hz).trans (mul_le_mul_of_nonneg_left ht (by norm_num))

theorem target_norm_le :
    ‖(WithLp.toLp 2 fun i => (t i : ℝ) : Ambient m)‖ ≤ (2 : ℝ) ^ (m + targetBits t) := by
  apply norm_le_dyadic
  intro i
  have h : (t i).num.natAbs.size ≤ targetBits t := by
    rw [targetBits_eq]
    exact Finset.single_le_sum (f := fun k => (t k).num.natAbs.size)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  change |(t i : ℝ)| ≤ _
  have he : |t i| ≤ 2 ^ targetBits t :=
    (rat_abs_le _).trans (pow_le_pow_right₀ (by norm_num) h)
  exact_mod_cast he

/-- The target contribution, including the factor of two in the triangle
inequality, fits even when the target has no entries. -/
theorem target_cost : m + targetBits t + 1 ≤ (cvpBits A t).length / 2 := by
  rw [cvp_length_eq, svp_length_eq]
  omega

/-- The full signed field fits in the CVP input length. In the one-row
case we use the bit contributed by the positive target denominator. -/
theorem nearest_field_le (hA : LinearIndependent ℚ A.col) {z : Coeff n}
    (hz : Nearest A t z) (j : Fin n) :
    2 * (z j).natAbs.size + 2 ≤ (cvpBits A t).length := by
  have h := nearest_size_of_target_norm A t hA hz (target_norm_le t) j
  have hm : 0 < m := j.pos.trans_le (rank_le_rows A hA)
  let i : Fin m := ⟨0, hm⟩
  have hd : 0 < ∑ k, (t k).den.size :=
    (Nat.size_pos.mpr (t i).den_pos).trans_le
      (Finset.single_le_sum (f := fun k => (t k).den.size)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  rw [cvp_length_eq]
  omega

/-- A nearest tuple has at most half the CVP input length per magnitude. -/
theorem nearest_size_le (hA : LinearIndependent ℚ A.col) {z : Coeff n}
    (hz : Nearest A t z) (j : Fin n) :
    (z j).natAbs.size ≤ (cvpBits A t).length / 2 := by
  have := nearest_field_le A t hA hz j
  omega

theorem nearest_abs_lt (hA : LinearIndependent ℚ A.col) {z : Coeff n}
    (hz : Nearest A t z) (j : Fin n) :
    (z j).natAbs < 2 ^ ((cvpBits A t).length / 2) :=
  Nat.size_le.mp (nearest_size_le A t hA hz j)

/-- Rank-sensitive CVP length bound, exact when the rank is zero. -/
theorem nearest_answer_length_rank (hA : LinearIndependent ℚ A.col) {z : Coeff n}
    (hz : Nearest A t z) :
    (answer z).length ≤ n * (cvpBits A t).length + 1 :=
  answer_length_of_fields (nearest_field_le A t hA hz)

/-- The same quadratic works for every tagged nearest reply in every rank. -/
theorem nearest_answer_length (hA : LinearIndependent ℚ A.col) {z : Coeff n}
    (hz : Nearest A t z) :
    (answer z).length ≤ cap (cvpBits A t).length :=
  (nearest_answer_length_rank A t hA hz).trans
    (rank_length_le_cap ((rank_cost A hA).trans (svp_length_le_cvp A t)))

end CVPRelease.ShortBits
