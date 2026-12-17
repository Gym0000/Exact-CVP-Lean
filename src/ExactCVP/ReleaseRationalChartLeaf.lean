import ExactCVP.ReleaseRationalChartWidths
import ExactCVP.ReleaseRationalChartReverse

/-!
# Conditional sampling on the actual level

The suffix is an integer tuple. The implementation receives neither a chart
nor coordinates in an isometry. The comparison with the GPV distribution
requires only positive squared scale. The comparison with the chart's
normalizer estimates additionally checks the width premise by rational arithmetic.
-/

namespace CVPRelease.RationalChart

open CVP.FixedMoves (Ambient)
open CVP.BinaryFiber CVP.FlagBasis CVPBase GDD.Sampling

variable {m b r k n₀ : ℕ} (A : Matrix (Fin m) (Fin (15*b+r)) ℚ)
    (M : Maps (15*b) r) (J : ℕ) (hk : k ≤ 15*b+r)

/-- Conditional prefix sampler specialized to the sheared leaf. -/
def levelReader (Q : ℚ) (target : Fin m → ℚ) (y : Fin (15*b+r-k) → ℤ) (precision : ℕ) :
    Scalar.Tape (Reverse.tapeBits k (widthBits (levelMatrix A M J) hk Q) precision) →
      (Fin k → ℤ) :=
  reader (levelMatrix A M J) hk Q target (levelLift A M J k y) precision

/-- The output point in the original integer coefficients. -/
def levelCoeffs (Q : ℚ) (target : Fin m → ℚ) (y : Fin (15*b+r-k) → ℤ) (precision : ℕ)
    (x : Scalar.Tape (Reverse.tapeBits k (widthBits (levelMatrix A M J) hk Q) precision)) :
    Fin (15*b+r) → ℤ :=
  Shear.applyT M J (ChartBasis.concat (15*b+r) (levelReader A M J hk Q target y precision x) y)

variable (hA : LinearIndependent ℚ A.col) (hcut : 15*b ≤ k)
    (target : Fin m → ℚ) (y : Fin (15*b+r-k) → ℤ)

/-- Every tape gives the actual chart lift of its sampled prefix and supplied suffix. -/
theorem levelCoeffs_point (Q : ℚ) (precision : ℕ)
    (x : Scalar.Tape (Reverse.tapeBits k (widthBits (levelMatrix A M J) hk Q) precision)) :
    CVP.FixedMoves.point A (levelCoeffs A M J hk Q target y precision x) =
      ((levelChart A M J hA hk hcut).split
        (suffix A hA hk y, levelReader A M J hk Q target y precision x) : Ambient m) := by
  rw [levelChart_split, ← evalInt_eq, evalInt_point]
  rfl

include hcut in
theorem levelCoeffs_suffix (Q : ℚ) (precision : ℕ)
    (x : Scalar.Tape (Reverse.tapeBits k (widthBits (levelMatrix A M J) hk Q) precision)) :
    ChartBasis.suffixCoeffs hk (levelCoeffs A M J hk Q target y precision x) = y := by
  rw [levelCoeffs, ChartBasis.suffixCoeffs_applyT hk M J hcut, ChartBasis.suffixCoeffs_concat]

variable {Q : ℚ} (hQ : 0 < Q)

/-- The standard GPV coordinates of the actual sheared basis have exactly the
rationally specified ideal kernel. The frame is constructed by the chart. -/
theorem level_gpvCoordinates :
    let a := levelChart A M J hA hk hcut
    let I := GPVChart.isometry (ShortRank.finrank_flag (columnMap A) (columnMap_injective A hA) hk)
    let B := GPVChart.basis a (level_span A M J) I
    gpvCoordinates B (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hQ : (0 : ℝ) < (Q : ℝ)))
        (GPVChart.shift a I (euclideanEmbedding target) (suffix A hA hk y)) =
      reversePMF 0 k (Reverse.idealKernel (levelWidthSq A M J hk Q)
        (levelCenter A M J hk target y) (levelWidthSq_pos A M J hA hk hQ)) := by
  intro a I B
  have hp : (0 : ℝ) < (Q : ℝ) := Rat.cast_pos.mpr hQ
  exact gpvCoordinates_eq_reverse (levelMatrix A M J) hk a
    (levelChart_prefixVector A M J hA hk hcut) target _ _
    (levelChart_representative A M J hA hk hcut y) (Real.sq_sqrt hp.le)
    (levelWidthSq_pos A M J hA hk hQ) I B (GPVChart.basis_compatible a (level_span A M J) I)
    (Real.sqrt_pos.mpr hp)

/-- A guarantee for every positive rational squared scale, without a width test. -/
theorem levelReader_tv_gpv {precision : ℕ} (hp : 1 ≤ precision) :
    let a := levelChart A M J hA hk hcut
    let I := GPVChart.isometry (ShortRank.finrank_flag (columnMap A) (columnMap_injective A hA) hk)
    let B := GPVChart.basis a (level_span A M J) I
    GDD.Prob.tvDist ((Draw.uniform _).map (levelReader A M J hk Q target y precision))
      (gpvCoordinates B (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hQ : (0 : ℝ) < (Q : ℝ)))
        (GPVChart.shift a I (euclideanEmbedding target) (suffix A hA hk y))) ≤
      (k : ℝ) / 2 ^ precision := by
  have he := level_gpvCoordinates A M J hk hA hcut target y hQ
  dsimp only at he ⊢
  rw [he]
  exact reader_tv (levelMatrix A M J) hk target (levelLift A M J k y)
    (levelWidthSq_pos A M J hA hk hQ) hp

variable (hn : 4 ≤ n₀) (hsize : k ≤ n₀) (hpass : k ≤ (wideCut (levelMatrix A M J) Q n₀).val)

include hQ hn hpass in
theorem level_wide :
    GPVChart.prefixMax (levelChart A M J hA hk hcut) * (n₀ : ℝ)^2 ≤ Real.sqrt (Q : ℝ) :=
  (wideCut_iff _ hk _ (levelChart_prefixVector A M J hA hk hcut)
    (Real.sq_sqrt (Rat.cast_nonneg.mpr hQ.le)) (Real.sqrt_nonneg _) (by omega : 0 < n₀)).mp hpass

/-- The only scale hypothesis for constructing the chart law beyond positivity
is the finite test on the rational level matrix. -/
theorem levelChart_draw :
    (GPVChart.chartLaw (levelChart A M J hA hk hcut) (level_span A M J)
      (ShortRank.finrank_flag _ (columnMap_injective A hA) hk) (euclideanEmbedding target)
      hn hsize (level_wide A M J hk hA hcut hQ hn hpass)).draw (suffix A hA hk y) =
      reversePMF 0 k (Reverse.idealKernel (levelWidthSq A M J hk Q)
        (levelCenter A M J hk target y) (levelWidthSq_pos A M J hA hk hQ)) :=
  chartLaw_draw_eq _ hk _ (levelChart_prefixVector A M J hA hk hcut) target _ _
    (levelChart_representative A M J hA hk hcut y) (Real.sq_sqrt (Rat.cast_nonneg.mpr hQ.le))
    (level_span A M J) (ShortRank.finrank_flag _ (columnMap_injective A hA) hk)
    hn hsize (level_wide A M J hk hA hcut hQ hn hpass) (levelWidthSq_pos A M J hA hk hQ)

theorem levelReader_tv_chartLaw {precision : ℕ} (hp : 1 ≤ precision) :
    GDD.Prob.tvDist ((Draw.uniform _).map (levelReader A M J hk Q target y precision))
      ((GPVChart.chartLaw (levelChart A M J hA hk hcut) (level_span A M J)
        (ShortRank.finrank_flag _ (columnMap_injective A hA) hk) (euclideanEmbedding target)
        hn hsize (level_wide A M J hk hA hcut hQ hn hpass)).draw (suffix A hA hk y)) ≤
        (k : ℝ) / 2 ^ precision := by
  rw [levelChart_draw A M J hk hA hcut target y hQ hn hsize hpass]
  exact reader_tv (levelMatrix A M J) hk target (levelLift A M J k y)
    (levelWidthSq_pos A M J hA hk hQ) hp

#print axioms levelReader
#print axioms levelCoeffs
#print axioms levelCoeffs_point
#print axioms levelCoeffs_suffix
#print axioms level_gpvCoordinates
#print axioms levelReader_tv_gpv
#print axioms level_wide
#print axioms levelChart_draw
#print axioms levelReader_tv_chartLaw

end CVPRelease.RationalChart
