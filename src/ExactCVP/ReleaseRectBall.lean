import ExactCVP.ReleaseRectRank

/-!
# A public exponent for a dyadic ball

The rational input encoding bounds the product of denominators. This gives
a uniform lower bound on the first minimum in positive rank, so for a public
radius limit the exponent can be fixed before the unknown point is specified.
-/

namespace CVPRelease.Rect

open CVP.FixedMoves CVPBase.Distance GDD.External GDD.Lattice
open LinftySVP.Algorithm (Program)

/-- Exponent for all points of norm at most `2^u` when the basis has `L` input bits. -/
def ballExponent (n L u : ℕ) : ℕ := n * (L + u + 2)

variable {m n : ℕ} (A : Spec.Basis m n)

/-- The zero target contributes no factors to the common denominator. -/
theorem denominator_le : denominator A 0 ≤ 2 ^ (Spec.svpBits A).length := by
  have h (i : Fin m) (j : Fin n) : (A i j).den ≤ 2 ^ Wire.fractionLength (A i j) := by
    apply (Nat.lt_size_self _).le.trans
    apply Nat.pow_le_pow_right (by decide)
    rw [Wire.fractionLength_eq]
    omega
  simp only [denominator, Pi.zero_apply, Rat.den_zero, one_mul]
  calc
    _ ≤ ∏ i, ∏ j, 2 ^ Wire.fractionLength (A i j) :=
      Finset.prod_le_prod fun i _ => Finset.prod_le_prod fun j _ => h i j
    _ = 2 ^ (∑ i, ∑ j, Wire.fractionLength (A i j)) := by
      simp only [Finset.prod_pow_eq_pow_sum]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by rw [Wire.svpBits_length]; omega)

variable (hA : LinearIndependent ℚ A.col)

/-- A lower bound using just the public bit length, irrespective of the row count. -/
theorem minimum_lower (hn : 0 < n) :
    1 / (2 : ℝ) ^ (Spec.svpBits A).length ≤ firstMinimum (Isometry.basis A hA).points := by
  let B := Isometry.basis A hA
  obtain ⟨v, hv, hv0, he⟩ := GFH.firstMinimum_attained B.points (GFH.basis_has_nonzero_point B hn)
  obtain ⟨c, rfl⟩ := B.mem_points_iff.mp hv
  have hnorm : ‖B.point c‖ = ‖point A c‖ := sameNorm A hA c
  have hc : point A c ≠ 0 := norm_pos_iff.mp (hnorm ▸ norm_pos_iff.mpr hv0)
  have hpos : (0 : ℝ) < denominator A 0 := by exact_mod_cast denominator_pos A 0
  rw [← he, hnorm]
  refine (one_div_le_one_div_of_le hpos (by exact_mod_cast denominator_le A)).trans ?_
  rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), div_pow, one_pow]
  exact lattice_gap A ⟨c, rfl⟩ hc

theorem dyadic_packing (L u : ℕ) :
    1 + 2 * (2 : ℝ) ^ u / (1 / 2 ^ L) ≤ 2 ^ (L + u + 2) := by
  have h : (1 : ℝ) ≤ 2 ^ L * 2 ^ u :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  rw [one_div, div_inv_eq_mul, pow_add, pow_add]
  linarith only [h]

include hA in
/-- This count bound is simultaneous for the whole ball. Nonzero membership
alone gives the positive rank needed to use the first minimum. -/
theorem ball_count (u : ℕ) {x : Ambient m} (hx : x ∈ lattice A)
    (h0 : x ≠ 0) (hu : ‖x‖ ≤ (2 : ℝ) ^ u) :
    Mixture.coeffCount (point A) x ≤ 2 ^ ballExponent n (Spec.svpBits A).length u := by
  obtain ⟨c, rfl⟩ := hx
  have hnorm := sameNorm A hA c
  have hn := Mixture.rank_pos_of_ne_zero
    (norm_pos_iff.mp (hnorm.symm ▸ norm_pos_iff.mpr h0))
  rw [(sameNorm A hA).count_eq]
  exact Range.withinCount_packing _ (by positivity) (minimum_lower A hA hn)
    (dyadic_packing _ u) _ (hnorm.le.trans hu)

include hA in
/-- No estimate of the unknown coefficient count or of a shortest vector
is needed when a dyadic radius bound is given in advance. -/
theorem points_rank_ball {S : Program} {ρ : ℝ} (hS : Spec.ExactSVP S ρ) (u : ℕ) :
    let H := ballExponent n (Spec.svpBits A).length u
    ∀ x ∈ lattice A, x ≠ 0 → ‖x‖ ≤ (2 : ℝ) ^ u →
      1 / (4718592 * ((H : ℝ) + 17) * (Range.binCount H : ℝ) ^ 2 *
        Mixture.coeffCount (point A) x) ≤ (points A S (cost hS) H x).toReal :=
  fun _ hx h0 hu => points_rank A hS hA hx h0 _ (ball_count A hA u hx h0 hu)

end CVPRelease.Rect
