import ExactCVP.ReleaseNextWindow

/-!
# The mass at the returned successor scale

When the first remaining column sets the width, the factor-two HKZ test
at that very column gives a lower bound for the minimum of the image.
Otherwise the estimate at the window width applies unchanged.
-/

namespace CVPRelease.Next

open CVP.FlagBasis CVP.GaussianMass CVP.Parameters CVP.RankGap Filter
open CVP.ParityMass.Discrete (rank)
open Pick ShortRank

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m n i t : ℕ} {s s' : ℝ}
    (L : AddSubgroup E) (B : (Fin m → ℝ) →ₗ[ℝ] E)

/-- The minimum here is the infimum over the nonzero points of the
actual image. The first excluded column supplies the test at this cut. -/
theorem minimum_of_larger (hHKZ : TwoHKZ L B) (hn : 0 < n) (a : Fin m)
    (hroot : s' = max (w s n i) (gsLength B a / (4 * (n : ℝ))))
    (hlt : w s n i < s') :
    2 * (n : ℝ) * s' = gsLength B a / 2 ∧
      2 * (n : ℝ) * s' ≤ suffixMinimum L B a := by
  have hlt' := hlt.trans_eq hroot
  have hright := (lt_max_iff.mp hlt').resolve_left (lt_irrefl _)
  have he : 2 * (n : ℝ) * s' = gsLength B a / 2 := by
    rw [hroot, max_eq_right hright.le]
    field_simp
    ring
  have h := hHKZ a
  rw [project_column_eq_gs] at h
  exact ⟨he, he.trans_le h⟩

/-- Both branches refer to the same image and the same successor scale.
The equality case includes ties between the two variance candidates. -/
structure ScaleSpec (s : ℝ) (n i : ℕ) (a : Fin m) (s' : ℝ) : Prop where
  le : w s n i ≤ s'
  positive : 0 < s'
  finite : FiniteMass (projectedGroup L (flag B a.val) : Set E) s'
  larger : w s n i < s' →
    2 * (n : ℝ) * s' = gsLength B a / 2 ∧
    2 * (n : ℝ) * s' ≤ suffixMinimum L B a ∧
    mass (projectedGroup L (flag B a.val) : Set E) s' ≤ 2
  mass_le : mass (projectedGroup L (flag B a.val) : Set E) s' ≤
    (2 : ℝ) ^ (2 + 7 * ell n * (n / ell n ^ 3))

variable {L B}

/-- At the column width the growth factor in the direct flag estimate
is one. This covers the positive budgets below four as well. -/
private theorem mass_at_column (hB : Function.Injective B) (hL : (L : Set E) = lattice B)
    (hHKZ : TwoHKZ L B) (hm : m ≤ n) (H : ProjectionSpec L B s n i t) (ht : t < m)
    (hle : w s n i ≤ s') (he : 2 * (n : ℝ) * s' = gsLength B ⟨t, ht⟩ / 2) :
    mass (projectedGroup L (flag B t) : Set E) s' ≤ 2 := by
  have hn : 0 < n := by omega
  have hp := (w_pos H.positive n i).trans_le hle
  have hR := (r_le_upper hn H.positive i).trans
    (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n))
  have hcut := H.cut_eq
  subst t
  have hwidth : gsLength B ⟨k B (r s n i), ht⟩ / (4 * (n : ℝ)) = s' := by
    rw [div_eq_iff (by positivity)]
    linarith only [he]
  have h := (FlagWindow.gsPrefix_light_next L B hB hL hHKZ (r_pos H.positive n i) hR
    ht ((Nat.sub_le _ _).trans hm) hp le_rfl).2
  unfold gsLength k at hwidth
  rwa [hwidth, div_self hp.ne', max_self, one_pow, mul_one] at h

/-- The returned rational variance and the computed projection suffice.
There is no requirement that one of the two candidates be larger. -/
theorem scale_spec {xs : Fin m → ℚ} {v : ℚ}
    (hB : Function.Injective B) (hL : (L : Set E) = lattice B)
    (hHKZ : TwoHKZ L B) (hm : m ≤ n)
    (H : ProjectionSpec L B s n i t) (ht : t < m)
    (hv : SuccessorSpec xs B s n i ⟨t, ht⟩ v) :
    ScaleSpec L B s n i ⟨t, ht⟩ (Real.sqrt v) := by
  let a : Fin m := ⟨t, ht⟩
  let P := projectedGroup L (flag B t)
  let _ : DiscreteTopology P := H.discrete
  have hr : rank P ≤ n := H.rank_eq.trans_le ((Nat.sub_le m t).trans hm)
  have hp : 0 < Real.sqrt v := Real.sqrt_pos.mpr (Rat.cast_pos.mpr hv.positive)
  have hle : w s n i ≤ Real.sqrt v := (le_max_left _ _).trans_eq hv.root.symm
  have hlarge (hlt : w s n i < Real.sqrt v) :
      2 * (n : ℝ) * Real.sqrt v = gsLength B a / 2 ∧
      2 * (n : ℝ) * Real.sqrt v ≤ suffixMinimum L B a ∧
      mass (P : Set E) (Real.sqrt v) ≤ 2 := by
    obtain ⟨he, hmin⟩ := minimum_of_larger L B hHKZ (by omega : 0 < n) a hv.root hlt
    refine ⟨he, hmin, ?_⟩
    by_cases hn : 4 ≤ n
    · exact Light.mass_le_two_of_minimum P hr hn hp le_rfl hmin
    · exact mass_at_column hB hL hHKZ hm H ht hle he
  refine ⟨hle, hp, finite_mass P hp, hlarge, ?_⟩
  rcases hle.eq_or_lt with he | hlt
  · rw [← he]
    exact H.mass_le
  · exact (hlarge hlt).2.2.trans (le_self_pow₀ (by norm_num) (by omega))

/-- The depth budget pays for two bits beyond the multiplicity and the
integer half-padding exponent. At depth one, rounding down matters. -/
theorem four_weight_le {J p b : ℕ} {W : ℝ}
    (hJ : (2 * J + 1) * J + 4 ≤ p) (hb : b ≤ p / 2) (hW : W ≤ (2 : ℝ) ^ b) :
    4 * 4 ^ J * W ≤ (2 : ℝ) ^ p := by
  have hbits : 2 + 2 * J + b ≤ p := by
    by_cases h : 2 ≤ J
    · have := Nat.mul_le_mul_left (2 * J + 1) h
      omega
    interval_cases J <;> omega
  refine (mul_le_mul_of_nonneg_left hW (by positivity : (0 : ℝ) ≤ 4 * 4 ^ J)).trans ?_
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) hbits

/-- The dimension threshold is independent of the lattice, the selected
index, the next depth and the weight. It includes depths zero and one. -/
theorem eventually_four_weight :
    ∀ᶠ n in atTop, ∀ J ≤ maxDepth n, ∀ W : ℝ,
      W ≤ (2 : ℝ) ^ (2 + 7 * ell n * (n / ell n ^ 3)) →
        4 * 4 ^ J * W ≤ (2 : ℝ) ^ padding n := by
  filter_upwards [Depth.tendsto_ell.eventually (eventually_ge_atTop 28),
    Depth.tendsto_padding.eventually (eventually_ge_atTop 8), Depth.eventually_depth_bits]
    with n hℓ hp hdepth J hJ W hW
  exact four_weight_le (hdepth J hJ) (Light.exponent_le_half_padding hℓ hp) hW

end CVPRelease.Next
