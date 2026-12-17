import ExactCVP.ReleaseChartBasis
import ExactCVP.ReleaseGPVChart
import ExactCVP.ReleaseIsometry
import ExactCVP.ReleaseGridMatrix
import CVP.SmallRankGS
import CVPBase.Lattice.EuclideanGS
import ExactCVP.ReleaseRationalChartCoordinates
import ExactCVP.ReleaseRationalChartLeaf
import ExactCVP.ReleaseRationalChartBoundary

/-!
# Exact rational parameters for the leaf basis

* `center` and `widthSq` compute the scalar parameters from the rectangular
  matrix. `prefixCenter_eq` and `prefixWidth_sq` identify them with the
  chart parameters. The formulas below display the rational arithmetic.
* `levelMatrix`, `levelLift`, `levelCenter` and `levelWidthSq` take the binary
  key, level and integer coordinates directly. `sheared_parameters` relates
  them to the actual sheared chart. `levelCenter_later` gives the equivalent
  triangular formula on the concatenated tuple.
* `level_gpvCoordinates` identifies the ideal reverse law for every positive
  rational squared scale. `levelReader_tv_gpv` bounds the conditional error of
  the finite reader. `wideCut_iff` and `levelChart_draw` give the additional
  comparison with the chart law at a sufficiently large scale.

Real linear maps, projections and isometries occur on the specification side.
The executable inputs and outputs use only rational and integer coordinates,
natural numbers, binary keys and bits. No rational square root is required.
-/

namespace CVPRelease.RationalChart

open CVP.FixedMoves (Ambient)
open CVP.BinaryFiber CVP.FlagBasis CVPBase
open scoped Matrix InnerProductSpace

section Prefix

variable {m n d : ℕ} (C : Matrix (Fin m) (Fin n) ℚ) (hd : d ≤ n)
    {K P : AddSubgroup (Ambient m)}
    (a : Chart.Data K P (flag (columnMap C) d) d)
    (hv : ∀ i, GPVChart.prefixVector a i = column (columnMap C) (i.castLE hd))

include hv

/-- The exact center on a family of specified lifts. The pointwise version
`prefixCenter_eq` only requires the lift at the point being sampled. -/
theorem prefixCenter_formula (target : Fin m → ℚ) (u : P → Fin m → ℚ)
    (hu : ∀ p, (a.representative p : Ambient m) = euclideanEmbedding (u p))
    (p : P) (i : Fin d) (z : Fin d → ℤ) :
    GPVChart.prefixCenter a (euclideanEmbedding target) p i z =
      ((-(rationalGS C (i.castLE hd) ⬝ᵥ
          (u p - target + ∑ j ∈ Finset.Ioi i, z j • C.col (j.castLE hd))) /
        gsLengthSq C (i.castLE hd) : ℚ) : ℝ) := by
  rw [prefixCenter_eq C hd a hv target (u p) p (hu p), center_eq]

/-- Only the current direction has to be nonzero for strict positivity.
The equality of squares itself holds for every direction. -/
theorem prefixWidth_formula {s : ℝ} {Q : ℚ} (hs : s^2 = (Q : ℝ)) (hQ : 0 < Q)
    (i : Fin d) (hi : rationalGS C (i.castLE hd) ≠ 0) :
    0 < widthSq C hd Q i ∧
    ((Q / gsLengthSq C (i.castLE hd) : ℚ) : ℝ) = GPVChart.prefixWidth a s i ^ 2 := by
  exact ⟨widthSq_pos_of_ne C hd hQ i hi, by rw [prefixWidth_sq C hd a hv hs, widthSq_eq]⟩

end Prefix

section Level

variable {m b r k : ℕ} (A : Matrix (Fin m) (Fin (15*b+r)) ℚ)
    (M : Maps (15*b) r) (J : ℕ) (hA : LinearIndependent ℚ A.col)
    (hk : k ≤ 15*b+r) (hcut : 15*b ≤ k)
    (target : Fin m → ℚ) (y : Fin (15*b+r-k) → ℤ)

/-- In any chosen frame, the chart shift pulled back to the rows is exactly
the computed prefix component of the signed displacement. -/
theorem levelChart_shift (I : flag (columnMap A) k ≃ₗᵢ[ℝ] GDD.Lattice.E k) :
    (I.symm (GPVChart.shift (levelChart A M J hA hk hcut) I (euclideanEmbedding target)
      (suffix A hA hk y)) : Ambient m) =
        euclideanEmbedding (prefixShift (levelMatrix A M J) k target y) := by
  rw [GPVChart.shift, I.symm_apply_apply, levelChart_prefixShift A M J hA hk hcut]

/-- Combined contract for a level, with no geometric input beyond the rational
presentation and no oracle for the suffix lift. The suffix shift can be
computed once with the original matrix for every key and level at this cut. -/
theorem sheared_parameters {s : ℝ} {Q : ℚ} (hs : s^2 = (Q : ℝ)) (hQ : 0 < Q) :
    let C := levelMatrix A M J
    let a := ChartBasis.shearedData (columnMap A) (columnMap_injective A hA) hk M J hcut
    let p := ChartBasis.suffixEquiv (columnMap A) (columnMap_injective A hA) hk y
    let S := flag (columnMap A) k
    C = A * (Int.castRingHom ℚ).mapMatrix (Shear.T M J) ∧
    LinearIndependent ℚ C.col ∧
    (∀ i, GPVChart.prefixVector a i = column (columnMap C) (i.castLE hk)) ∧
    (a.representative p : Ambient m) = euclideanEmbedding (levelLift A M J k y) ∧
    Sᗮ.starProjection (euclideanEmbedding (levelLift A M J k y)) = (p : Ambient m) ∧
    -Sᗮ.starProjection (euclideanEmbedding target) + (p : Ambient m) =
      euclideanEmbedding (suffixShift A k target y) ∧
    S.starProjection ((a.representative p : Ambient m) - euclideanEmbedding target) =
      euclideanEmbedding (prefixShift C k target y) ∧
    (∀ i z, GPVChart.prefixCenter a (euclideanEmbedding target) p i z =
      (levelCenter A M J hk target y i z : ℝ)) ∧
    ∀ i, 0 < levelWidthSq A M J hk Q i ∧
      GPVChart.prefixWidth a s i ^ 2 = (levelWidthSq A M J hk Q i : ℝ) := by
  exact ⟨levelMatrix_eq A M J, levelMatrix_independent A M J hA,
    levelChart_prefixVector A M J hA hk hcut, levelChart_representative A M J hA hk hcut y,
    project_levelLift A M J hA hk hcut y, (embed_suffixShift A hA hk target y).symm,
    (levelChart_prefixShift A M J hA hk hcut target y).symm,
    levelChart_prefixCenter A M J hA hk hcut target y,
    fun i => ⟨levelWidthSq_pos A M J hA hk hQ i, levelChart_prefixWidth_sq A M J hA hk hcut hs i⟩⟩

end Level

-- The public computations are independent of axioms.
#print axioms Exact.gs
#print axioms center
#print axioms widthSq
#print axioms prefixShift
#print axioms suffixShift
#print axioms levelMatrix
#print axioms levelLift
#print axioms levelCenter
#print axioms levelWidthSq
#print axioms wideCut
#print axioms levelReader
#print axioms levelCoeffs

-- Geometric identities, reverse laws and the actual finite sampler.
#print axioms prefixCenter_formula
#print axioms prefixWidth_formula
#print axioms levelChart_shift
#print axioms sheared_parameters
#print axioms levelCenter_later
#print axioms idealKernel_eq
#print axioms level_gpvCoordinates
#print axioms levelChart_draw
#print axioms levelReader_tv_gpv
#print axioms levelReader_tv_chartLaw

end CVPRelease.RationalChart
