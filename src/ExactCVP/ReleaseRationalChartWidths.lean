import ExactCVP.ReleaseRationalChartShear

/-!
# Exact width checks

For the chart law one needs a simultaneous lower bound on the scalar
widths. The first failure of a rational squared comparison determines all
admissible prefix cuts. The last part tracks the diagonal shear factors.
-/

namespace CVPRelease.RationalChart

open CVP.FixedMoves (Ambient)
open CVP.BinaryFiber CVP.FlagBasis CVPBase InnerProductSpace
open Scalar (Fraction)
open scoped InnerProductSpace Matrix NNReal

section Wide

variable {m n d : ℕ} (C : Matrix (Fin m) (Fin n) ℚ)

/-- Largest prefix passing the squared test at every index. Equality passes. -/
def wideCut (Q : ℚ) (n₀ : ℕ) : Fin (n+1) :=
  let t := Exact.table C n
  let scale := (Fraction.natural n₀).pow 4
  ShortRank.firstFailure fun i =>
    ((Fraction.encode (Exact.dot (t i) (t i))).mul scale).le (Fraction.encode Q)

theorem le_wideCut_iff (hd : d ≤ n) (Q : ℚ) (n₀ : ℕ) :
    d ≤ (wideCut C Q n₀).val ↔
      ∀ i : Fin d, gsLengthSq C (i.castLE hd) * (n₀ : ℚ)^4 ≤ Q := by
  have htable : Exact.table C n = rationalGS C := funext fun i => Exact.table_eq C n i i.isLt
  simp only [wideCut, ShortRank.le_firstFailure_iff, htable, Exact.dot_eq, Fraction.natural_eq,
    Fraction.pow_eq, Fraction.mul_eq, Fraction.le_eq, decide_eq_true_eq, gsLengthSq]
  exact ⟨fun h i => h.2 _ i.isLt, fun h => ⟨hd, fun i hi => h ⟨i.val, hi⟩⟩⟩

/-- Exact equivalence with the analytic premise in the chart law. This includes
the empty maximum and places no condition on the remaining columns. -/
theorem wideCut_iff (hd : d ≤ n) {K P : AddSubgroup (Ambient m)} {S : Submodule ℝ (Ambient m)}
    (a : Chart.Data K P S d)
    (hv : ∀ i, GPVChart.prefixVector a i = column (columnMap C) (i.castLE hd))
    {Q : ℚ} {s : ℝ} (hs : s ^ 2 = (Q : ℝ)) (hs₀ : 0 ≤ s) {n₀ : ℕ} (hn : 0 < n₀) :
    d ≤ (wideCut C Q n₀).val ↔ GPVChart.prefixMax a * (n₀ : ℝ)^2 ≤ s := by
  have hpos : 0 < (n₀ : ℝ)^2 := by positivity
  have each (i : Fin d) :
      gsLengthSq C (i.castLE hd) * (n₀ : ℚ)^4 ≤ Q ↔
        ‖gramSchmidt ℝ (GPVChart.prefixVector a) i‖ ≤ s / (n₀ : ℝ)^2 := by
    rw [← Rat.cast_le (K := ℝ), Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
      ← prefixGS_norm_sq C hd a hv, ← hs, le_div_iff₀ hpos,
      ← sq_le_sq₀ (mul_nonneg (norm_nonneg _) hpos.le) hs₀, mul_pow, ← pow_mul]
  rw [le_wideCut_iff C hd, ← le_div_iff₀ hpos]
  constructor
  · exact fun h => GPVChart.prefixMax_le a (div_nonneg hs₀ hpos.le) fun i => (each i).mp (h i)
  · intro h i
    apply (each i).mpr
    refine le_trans ?_ h
    exact NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun j => ‖gramSchmidt ℝ (GPVChart.prefixVector a) j‖₊)
        (Finset.mem_univ i))

end Wide

section Scaling

variable {m b r k : ℕ} (A : Matrix (Fin m) (Fin (15*b+r)) ℚ)
    (M : Maps (15*b) r) (J : ℕ)

/-- The rational GS vectors of the level scale by the diagonal entries,
regardless of the off-diagonal key or any linear dependence. -/
theorem level_rationalGS (i : Fin (15*b+r)) :
    rationalGS (levelMatrix A M J) i = (Shear.T M J i i : ℚ) • rationalGS A i := by
  have he (C : Matrix (Fin m) (Fin (15*b+r)) ℚ) :
      euclideanEmbedding (rationalGS C i) = gramSchmidt ℝ (column (columnMap C)) i := by
    rw [euclideanEmbedding_rationalGS, show column (columnMap C) =
      euclideanEmbedding ∘ C.col from funext (columnMap_column C)]
  apply euclideanEmbedding_injective
  rw [map_rat_smul, ← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_intCast, he, he,
    columnMap_levelMatrix, Shear.triangular_gramSchmidt _ (Shear.T_upper M J)
      (Shear.T_diag_ne_zero M J)]

theorem level_gsLengthSq (i : Fin (15*b+r)) :
    gsLengthSq (levelMatrix A M J) i = (Shear.T M J i i : ℚ)^2 * gsLengthSq A i := by
  rw [gsLengthSq, level_rationalGS, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, gsLengthSq, sq, mul_assoc]

/-- This formula reuses the lengths of the unsheared matrix at every level. -/
theorem levelWidthSq_eq (hk : k ≤ 15*b+r) (Q : ℚ) (i : Fin k) :
    levelWidthSq A M J hk Q i =
      Q / ((Shear.T M J (i.castLE hk) (i.castLE hk) : ℚ)^2 * gsLengthSq A (i.castLE hk)) := by
  rw [levelWidthSq, widthSq_eq, level_gsLengthSq]

end Scaling

#print axioms wideCut
#print axioms le_wideCut_iff
#print axioms wideCut_iff
#print axioms level_rationalGS
#print axioms level_gsLengthSq
#print axioms levelWidthSq_eq

end CVPRelease.RationalChart
