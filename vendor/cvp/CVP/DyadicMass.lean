module

public import CVP.SameCode
public import CVP.GaussianGrowth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A single centered comparison suffices for the short-vector cover

Pass from a wide scale to any smaller scale by monotonicity of the
probability that every digit is even. The short-vector argument uses
six such scales and writes a Gaussian in inverse-square units.
-/

public section
noncomputable section
namespace CVP.SameCode
open RankGap (mass mass_pos)
open GaussianMass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : AddSubgroup E) {s t K : ℝ}

theorem dyadic_eq (s : ℝ) (j : ℕ) :
    dyadicMass L (Real.pi / s^2) j = mass (L:Set E) (s / 2^j) := by
  refine tsum_congr fun l => ?_
  change weight _ _ = RankGap.weight _ (l:E)
  rw [weight, RankGap.weight, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
    div_pow, div_div_eq_mul_div]
  congr 1
  ring

variable [FiniteDimensional ℝ E] [DiscreteTopology L]

theorem comparison_down (ht : 0 < t) (hle : t ≤ s)
    (h : mass (L:Set E) s ≤ K * mass (L:Set E) (s/2)) :
    mass (L:Set E) t ≤ K * mass (L:Set E) (t/2) := by
  have hs := ht.trans_le hle
  have pos := mass_pos (finite_mass L (half_pos hs))
  have ht' := mass_pos (finite_mass L (half_pos ht))
  have cross := (div_le_div_iff₀ (mass_pos (finite_mass L hs))
    (mass_pos (finite_mass L ht))).mp (even_anti L ht hle)
  rw [← div_le_iff₀ ht']
  apply le_trans _ ((div_le_iff₀ pos).mpr h)
  rw [div_le_div_iff₀ ht' pos, mul_comm, mul_comm (mass _ s)]
  exact cross

theorem six_of_one {d : ℕ} (hs : 0 < s)
    (h : mass (L:Set E) s ≤ (2:ℝ)^(25*d) * mass (L:Set E) (s/2)) :
    SixBounds L (Real.pi/s^2) d := by
  intro j _
  rw [dyadic_eq, dyadic_eq, pow_succ, ← div_div]
  exact comparison_down L (by positivity)
    (div_le_self hs.le (one_le_pow₀ (by norm_num))) h

theorem summable_at (hs : 0 < s) :
    Summable fun l : L => weight (Real.pi/s^2) (l:E) := by
  have eq (x : E) : weight (Real.pi/s^2) x = RankGap.weight s x := by
    unfold weight RankGap.weight
    congr 1
    ring
  simp_rw [eq]
  exact finite_mass L hs

/-- No convergence or intermediate scale hypotheses appear in this endpoint. -/
theorem cover_of_one {a : ℝ} {d : ℕ} (hs : 0 < s)
    (h : mass (L:Set E) s ≤ (2:ℝ)^(25*d) * mass (L:Set E) (s/2))
    (scale : Real.pi / s^2 * a ≤ 1500 * d * Real.log 2) :
    ∃ S, ShortCover L a (2 ^ (100000 * d)) S :=
  short_cover_of_mass (by positivity) (summable_at L hs) (six_of_one L hs h) scale

end CVP.SameCode
