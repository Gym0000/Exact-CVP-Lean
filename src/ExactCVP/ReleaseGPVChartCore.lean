import ExactCVP.ReleaseChart
import ExactCVP.ReleaseTheta
import ExactCVP.ReleaseLeafTV

/-!
# Prefix geometry and scalar normalizers for a chart

The suffix chooses a representative, whose residual is projected onto the
prefix space. The basis compatibility equation is needed only to identify
the Gaussian numerator. The normalizer estimate holds for *every* shift
and coordinate history, including the empty history in dimension zero.
-/

noncomputable section

namespace CVPRelease.GPVChart

open CVP.RankGap GDD.Sampling GDD.Gaussian
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K P : AddSubgroup E} {S : Submodule ℝ E} {d n₀ : ℕ}
    (a : Chart.Data K P S d) (I : S ≃ₗᵢ[ℝ] GDD.Lattice.E d)
    (B : GDD.Lattice.Basis d)

/-- The chart's integer combination as a vector in the prefix space. -/
def direction (z : Fin d → ℤ) : S :=
  ⟨(a.directions z : E), (a.directions z).property.2⟩

/-- Compatibility keeps the chart's integer coordinates in their original order. -/
def Compatible : Prop := ∀ z, I (direction a z) = B.point z

/-- The prefix part of the residual of the chosen representative. -/
def shift (t : E) (p : P) : GDD.Lattice.E d :=
  I ⟨S.starProjection ((a.representative p : E) - t), S.starProjection_apply_mem _⟩

/-- The Euclidean affine point has exactly the norm of the prefix residual. -/
theorem norm_shift_add_point (h : Compatible a I B) (t : E) (p : P) (z : Fin d → ℤ) :
    ‖shift a I t p + B.point z‖ =
      ‖S.starProjection ((a.representative p : E) - t) + (a.directions z : E)‖ := by
  rw [shift, ← h z, ← map_add, I.norm_map]
  rfl

/-- The numerator of the GPV scan is the unnormalized chart weight. -/
theorem rho_shift_add_point (h : Compatible a I B) (t : E) (s : ℝ) (p : P) (z : Fin d → ℤ) :
    rho s (shift a I t p + B.point z) =
      weight s (S.starProjection ((a.representative p : E) - t) + (a.directions z : E)) := by
  rw [rho_eq_exp, norm_shift_add_point a I B h, weight]

/-- The joint weight uses the actual lift of the chart, at any ambient target. -/
theorem weight_split (h : Compatible a I B) (t : E) (s : ℝ) (p : P) (z : Fin d → ℤ) :
    weight s ((a.split (p, z) : E) - t) =
      weight s (-Sᗮ.starProjection t + (p : E)) * rho s (shift a I t p + B.point z) := by
  rw [a.weight_pair, rho_shift_add_point a I B h]

/-- Uniform error for at most `n₀` scalar Gaussians at quadratic width. -/
def epsilon (n₀ : ℕ) : ℝ := 2 * (n₀ : ℝ) * (1 / 2 : ℝ) ^ (n₀ ^ 3)

theorem epsilon_nonneg (n₀ : ℕ) : 0 ≤ epsilon n₀ := by
  unfold epsilon
  positivity

theorem epsilon_le_quarter (hn : 4 ≤ n₀) : epsilon n₀ ≤ 1 / 4 := by
  have hsq : 8 ≤ n₀ ^ 2 := le_trans (by decide : 8 ≤ 4 ^ 2) (Nat.pow_le_pow_left hn 2)
  have h : 8 * n₀ ≤ 2 ^ (n₀ ^ 3) := calc
    8 * n₀ ≤ n₀ ^ 2 * n₀ := Nat.mul_le_mul_right n₀ hsq
    _ = n₀ ^ 3 := (pow_succ n₀ 2).symm
    _ ≤ 2 ^ (n₀ ^ 3) := Nat.lt_two_pow_self.le
  unfold epsilon
  rw [one_div_pow, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
  have h' : 8 * (n₀ : ℝ) ≤ 2 ^ (n₀ ^ 3) := by exact_mod_cast h
  linarith only [h']

/-- The maximum bound gives a scalar width bound for every index that exists. -/
theorem sq_le_gsWidth {s : ℝ} (hwide : gsMax B * (n₀ : ℝ) ^ 2 ≤ s) (i : Fin d) :
    (n₀ : ℝ) ^ 2 ≤ gsWidth B s i := by
  rw [gsWidth_eq, le_div_iff₀ (norm_pos_iff.mpr (gsVector_ne_zero B i)), mul_comm]
  exact (mul_le_mul_of_nonneg_right (norm_gsVector_le_gsMax B i) (sq_nonneg _)).trans hwide

/-- Two-sided bounds for the *history-dependent* GPV denominator. -/
theorem normalizer_bounds {s : ℝ} (hn : 4 ≤ n₀) (hd : d ≤ n₀)
    (hwide : gsMax B * (n₀ : ℝ) ^ 2 ≤ s) (u : GDD.Lattice.E d) (z : Fin d → ℤ) :
    volumeFactor B.points s * (1 - epsilon n₀) ≤ gpvNormalizer B s u z ∧
      gpvNormalizer B s u z ≤ volumeFactor B.points s * (1 + epsilon n₀) := by
  rw [← prod_gsWidth_eq_volumeFactor B s, gpvNormalizer_eq,
    mul_comm _ (1 - epsilon n₀), mul_comm _ (1 + epsilon n₀)]
  exact Theta.prod_scalarTheta_bounds hn Finset.univ (by simpa using hd)
    (fun i _ => sq_le_gsWidth B hwide i) (fun i => gsCenter B u i z)

/-- An existing coordinate forces strict positivity of the width. -/
theorem width_pos_of_index {s : ℝ} (hn : 4 ≤ n₀) (hwide : gsMax B * (n₀ : ℝ) ^ 2 ≤ s)
    (i : Fin d) : 0 < s := by
  have hn' : 0 < n₀ := by omega
  exact lt_of_lt_of_le (mul_pos ((norm_pos_iff.mpr (gsVector_ne_zero B i)).trans_le
    (norm_gsVector_le_gsMax B i)) (by positivity)) hwide

end CVPRelease.GPVChart
