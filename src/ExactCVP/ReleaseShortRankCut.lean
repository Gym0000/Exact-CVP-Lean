import ExactCVP.ReleaseShortRankFlag
import ExactCVP.ReleaseShortRankPrefix

/-!
# The cut at the first long Gram–Schmidt vector

At a proper cut the HKZ test is used only at the first excluded column.
A vector outside the prefix has nonzero projection there. Its projected
length already exceeds the radius of the closed ball.
-/

noncomputable section
namespace CVPRelease.ShortRank

open CVP.FlagBasis CVP.RankGap InnerProductSpace
open scoped InnerProductSpace

variable {m k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : AddSubgroup E) (B : (Fin m → ℝ) →ₗ[ℝ] E) {R : ℝ}

/-- Squared GS lengths computed as inner products, without square roots. -/
def gsSquared (i : Fin m) : ℝ :=
  let g := gramSchmidt ℝ (column B) i
  ⟪g, g⟫_ℝ

/-- Longest initial segment whose widths are at most twice the ball radius. -/
def gsPrefix (R : ℝ) : Fin (m + 1) := squaredPrefix (gsSquared B) ((2 * R) ^ 2)

/-- Exact data for the squared lengths and cutoff suffice to run the scan
over the type in which those data are represented. -/
theorem squaredPrefix_eq_gsPrefix {α : Type*} [LinearOrder α] (f : α ↪o ℝ)
    (q : Fin m → α) (bound : α) (hq : ∀ i, f (q i) = gsSquared B i)
    (hb : f bound = (2 * R) ^ 2) : squaredPrefix q bound = gsPrefix B R := by
  apply squaredPrefix_congr
  intro i
  rw [← hq i, ← hb, f.le_iff_le]

/-- Correctness of the executable cutoff when the input consists of squared
lengths and the squared scale in an exactly ordered arithmetic type. -/
theorem shortPrefix_eq_gsPrefix {α : Type*} [Semiring α] [LinearOrder α]
    (f : α →+* ℝ) (hf : StrictMono f) (q : Fin m → α) (n : ℕ) (sSq : α) {s : ℝ}
    (hq : ∀ i, f (q i) = gsSquared B i) (hsq : f sSq = s ^ 2) :
    shortPrefix q n sSq = gsPrefix B ((n : ℝ) * s) := by
  refine squaredPrefix_eq_gsPrefix B (OrderEmbedding.ofStrictMono f hf) q _ hq ?_
  change f (((n : α) + n) ^ 2 * sSq) = _
  rw [map_mul, map_pow, map_add, map_natCast, hsq, ← two_mul, ← mul_pow, mul_assoc]

theorem gsSquared_le_iff (hR : 0 ≤ R) (i : Fin m) :
    gsSquared B i ≤ (2 * R) ^ 2 ↔ ‖gramSchmidt ℝ (column B) i‖ ≤ 2 * R := by
  rw [gsSquared, real_inner_self_eq_norm_sq, sq_le_sq₀ (norm_nonneg _) (by positivity)]

/-- All valid prefix lengths form the initial interval ending at the scan result. -/
theorem le_gsPrefix_iff (hR : 0 ≤ R) :
    k ≤ (gsPrefix B R).val ↔ k ≤ m ∧
      ∀ i : Fin m, i.val < k → ‖gramSchmidt ℝ (column B) i‖ ≤ 2 * R := by
  simp only [gsPrefix, le_squaredPrefix_iff, gsSquared_le_iff B hR]

theorem gsPrefix_greatest (hR : 0 ≤ R) :
    IsGreatest {j : ℕ | j ≤ m ∧ ∀ i : Fin m, i.val < j →
      ‖gramSchmidt ℝ (column B) i‖ ≤ 2 * R} (gsPrefix B R).val :=
  ⟨(le_gsPrefix_iff B hR).mp le_rfl, fun _ hj => (le_gsPrefix_iff B hR).mpr hj⟩

/-- The first excluded width is strictly too large. No ordering of widths
after that point, or anywhere else in the basis, is required. -/
theorem gsPrefix_eq_iff (hR : 0 ≤ R) :
    (gsPrefix B R).val = k ↔ k ≤ m ∧
      (∀ i : Fin m, i.val < k → ‖gramSchmidt ℝ (column B) i‖ ≤ 2 * R) ∧
      ∀ h : k < m, 2 * R < ‖gramSchmidt ℝ (column B) ⟨k, h⟩‖ := by
  simp only [gsPrefix, squaredPrefix_eq_iff, gsSquared_le_iff B hR, not_le]

variable [FiniteDimensional ℝ E]

theorem projection_eq_zero_iff (S : Submodule ℝ E) (x : E) :
    Sᗮ.starProjection x = 0 ↔ x ∈ S := by
  rw [Submodule.starProjection_orthogonal_val, sub_eq_zero, eq_comm,
    Submodule.starProjection_eq_self_iff]

/-- The full prefix needs no width test. At a proper cut we only need the
minimum bound at that one suffix. -/
theorem flag_contains_ball_of_cut (hB : Function.Injective B) (hL : (L : Set E) = lattice B)
    (hk : k ≤ m) (hcut : ∀ h : k < m, R < suffixMinimum L B ⟨k, h⟩) :
    ∀ x ∈ L, ‖x‖ ≤ R → x ∈ flag B k := by
  intro x hx hnorm
  rcases hk.eq_or_lt with rfl | h
  · apply lattice_subset_flag B hB
    rw [← hL]
    exact hx
  · by_contra hout
    have hne := mt (projection_eq_zero_iff (flag B k) x).mp hout
    have hmin := suffixMinimum_le L B ⟨k, h⟩ ⟨x, hx, rfl⟩ hne
    exact (hcut h).not_ge (hmin.trans (((flag B k)ᗮ.norm_starProjection_apply_le x).trans hnorm))

/-- The closed ball lies in the selected flag, including ties at the radius. -/
theorem gsPrefix_contains_ball (hB : Function.Injective B) (hL : (L : Set E) = lattice B)
    (hHKZ : TwoHKZ L B) (hR : 0 ≤ R) :
    ∀ x ∈ L, ‖x‖ ≤ R → x ∈ flag B (gsPrefix B R).val := by
  obtain ⟨hk, _, hfirst⟩ := (gsPrefix_eq_iff B hR).mp rfl
  apply flag_contains_ball_of_cut L B hB hL hk
  intro h
  refine lt_of_lt_of_le ?_ (hHKZ ⟨_, h⟩)
  rw [project_column_eq_gs]
  linarith only [hfirst h]

/-- Version for a supplied maximal prefix. -/
theorem flag_contains_ball (hB : Function.Injective B) (hL : (L : Set E) = lattice B)
    (hHKZ : TwoHKZ L B) (hR : 0 ≤ R)
    (hk : IsGreatest {j : ℕ | j ≤ m ∧ ∀ i : Fin m, i.val < j →
      ‖gramSchmidt ℝ (column B) i‖ ≤ 2 * R} k) :
    ∀ x ∈ L, ‖x‖ ≤ R → x ∈ flag B k := by
  rw [hk.unique (gsPrefix_greatest B hR)]
  exact gsPrefix_contains_ball L B hB hL hHKZ hR

end CVPRelease.ShortRank
