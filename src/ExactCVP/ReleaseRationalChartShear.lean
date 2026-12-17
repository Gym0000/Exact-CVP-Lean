import ExactCVP.ReleaseRationalChartProjection

/-!
# Specialization to the circular level chart

The level matrix, the representative and both scalar parameters are computed
from the rational input, binary key, level, cut and integer coordinates.
The geometric chart uses the original suffix enumeration at every level.
-/

namespace CVPRelease.RationalChart

open CVP.FixedMoves (Ambient)
open CVP.BinaryFiber CVP.FlagBasis CVP.RankGap CVPBase
open scoped Matrix InnerProductSpace

variable {m b r k : ℕ} (A : Matrix (Fin m) (Fin (15*b+r)) ℚ)
    (M : Maps (15*b) r) (J : ℕ)

/-- The exact columns of the level, in the original row coordinates. -/
def levelMatrix : Matrix (Fin m) (Fin (15*b+r)) ℚ := Exact.change A (Shear.T M J)

/-- Apply the integer shear to the zero-padded suffix before evaluating in `A`. -/
def levelLift (k : ℕ) (y : Fin (15*b+r-k) → ℤ) : Fin m → ℚ :=
  Exact.point A (Shear.applyT M J (ChartBasis.concat (15*b+r) (fun _ : Fin k => 0) y))

/-- The history-dependent rational center for the actual sheared prefix. -/
def levelCenter (hk : k ≤ 15*b+r) (target : Fin m → ℚ) (y : Fin (15*b+r-k) → ℤ) :
    Fin k → (Fin k → ℤ) → ℚ :=
  center (levelMatrix A M J) hk target (levelLift A M J k y)

/-- Level-dependent squared widths. They do not depend on the suffix or history. -/
def levelWidthSq (hk : k ≤ 15*b+r) (Q : ℚ) : Fin k → ℚ :=
  widthSq (levelMatrix A M J) hk Q

theorem levelMatrix_eq :
    levelMatrix A M J = A * (Int.castRingHom ℚ).mapMatrix (Shear.T M J) :=
  Exact.change_eq A _

theorem levelMatrix_independent (hA : LinearIndependent ℚ A.col) :
    LinearIndependent ℚ (levelMatrix A M J).col := by
  rw [levelMatrix_eq]
  apply Isometry.queryMatrix_independent A _ hA
  rw [Shear.det_T]
  positivity

theorem columnMap_levelMatrix :
    columnMap (levelMatrix A M J) = transform (columnMap A) (Shear.T M J) :=
  columnMap_change A _

theorem level_flag (k : ℕ) : flag (columnMap (levelMatrix A M J)) k = flag (columnMap A) k := by
  rw [columnMap_levelMatrix, Shear.flag_transform]

/-- Both evaluations of a level point agree over the rationals, before projection. -/
theorem levelPoint_eq (x : Fin (15*b+r) → ℤ) :
    Exact.point (levelMatrix A M J) x = Exact.point A (Shear.applyT M J x) := by
  apply euclideanEmbedding_injective
  rw [← evalInt_eq, ← evalInt_eq, evalInt_point, evalInt_point, levelMatrix_eq,
    Isometry.queryMatrix_point, Shear.applyT_eq]

theorem levelLift_eq (k : ℕ) (y : Fin (15*b+r-k) → ℤ) :
    levelLift A M J k y = suffixLift (levelMatrix A M J) k y :=
  (levelPoint_eq A M J _).symm

/-- Keeping the key and suffix fixed preserves the lift at every depth past the upper block. -/
theorem levelLift_depth (hcut : 15*b ≤ k) (I : ℕ) (y : Fin (15*b+r-k) → ℤ) :
    levelLift A M J k y = levelLift A M I k y :=
  congrArg (Exact.point A) (ChartBasis.applyT_zero_prefix_level M J hcut I y)

/-- The complete shifted suffix is independent of the key and level.
This holds for arbitrary input columns, including dependent families. -/
theorem suffixShift_level (hcut : 15*b ≤ k) (target : Fin m → ℚ) (y : Fin (15*b+r-k) → ℤ) :
    suffixShift (levelMatrix A M J) k target y = suffixShift A k target y := by
  apply euclideanEmbedding_injective
  rw [suffixShift, suffixShift, embed_projectOff, embed_projectOff, level_flag,
    displacement_eq, displacement_eq, map_sub, map_sub, map_sub, map_sub,
    embed_suffixLift, embed_suffixLift, columnMap_levelMatrix]
  exact congrArg (· - (flag (columnMap A) k)ᗮ.starProjection (euclideanEmbedding target))
    (Shear.project_evalInt (columnMap A) M J hcut _)

theorem levelWidthSq_pos (hA : LinearIndependent ℚ A.col) (hk : k ≤ 15*b+r)
    {Q : ℚ} (hQ : 0 < Q) (i : Fin k) : 0 < levelWidthSq A M J hk Q i :=
  widthSq_pos _ hk (levelMatrix_independent A M J hA) hQ i

noncomputable section

private theorem prefixVector_directions {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K P : AddSubgroup E} {S : Submodule ℝ E}
    (a : Chart.Data K P S k) (i : Fin k) :
    GPVChart.prefixVector a i = (a.directions (Pi.single i 1) : E) := rfl

/-- First identify the chart directions before specializing the ambient map. -/
theorem sheared_prefixVector {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (B : (Fin (15*b+r) → ℝ) →ₗ[ℝ] E)
    (hB : Function.Injective B) (hk : k ≤ 15*b+r) (M : Maps (15*b) r)
    (J : ℕ) (hcut : 15*b ≤ k) (i : Fin k) :
    GPVChart.prefixVector (ChartBasis.shearedData B hB hk M J hcut) i =
      column (transform B (Shear.T M J)) (i.castLE hk) :=
  (prefixVector_directions _ i).trans (ChartBasis.sheared_directions_single B hB hk M J hcut i)

variable (hA : LinearIndependent ℚ A.col) (hk : k ≤ 15*b+r) (hcut : 15*b ≤ k)

/-- The original enumeration, shared across keys and levels. -/
abbrev suffix := ChartBasis.suffixEquiv (columnMap A) (columnMap_injective A hA) hk

/-- The geometric side of the comparison is the existing sheared chart. -/
abbrev levelChart :=
  ChartBasis.shearedData (columnMap A) (columnMap_injective A hA) hk M J hcut

theorem levelChart_prefixVector (i : Fin k) :
    GPVChart.prefixVector (levelChart A M J hA hk hcut) i =
      column (columnMap (levelMatrix A M J)) (i.castLE hk) := by
  exact (sheared_prefixVector (columnMap A) (columnMap_injective A hA) hk M J hcut i).trans
    (congrArg (fun F => column F (i.castLE hk)) (columnMap_levelMatrix A M J).symm)

/-- In particular the prefix is in the same order as the ambient integer basis. -/
theorem levelChart_ambientBasis (i : Fin k) :
    GPVChart.prefixVector (levelChart A M J hA hk hcut) i =
      (Shear.ambientBasis M J (columnMap A) (columnMap_injective A hA) (i.castLE hk) :
        Ambient m) := by
  rw [levelChart_prefixVector, columnMap_levelMatrix, Shear.ambientBasis_apply]

theorem levelChart_representative (y : Fin (15*b+r-k) → ℤ) :
    ((levelChart A M J hA hk hcut).representative (suffix A hA hk y) : Ambient m) =
      euclideanEmbedding (levelLift A M J k y) := by
  rw [levelChart, ChartBasis.sheared_representative_applyT, suffix,
    AddEquiv.symm_apply_apply, evalInt_eq]
  rfl

/-- The complete point obtained after drawing the prefix has the original integer
coefficients given by the executable shear of the two concatenated blocks. -/
theorem levelChart_split (y : Fin (15*b+r-k) → ℤ) (z : Fin k → ℤ) :
    ((levelChart A M J hA hk hcut).split (suffix A hA hk y, z) : Ambient m) =
      euclideanEmbedding (Exact.point A (Shear.applyT M J (ChartBasis.concat (15*b+r) z y))) := by
  rw [levelChart, suffix, ChartBasis.sheared_split_suffixEquiv, ← evalInt_eq]
  rfl

include hcut in
/-- Projecting the computed representative gives the original suffix point. -/
theorem project_levelLift (y : Fin (15*b+r-k) → ℤ) :
    (flag (columnMap A) k)ᗮ.starProjection (euclideanEmbedding (levelLift A M J k y)) =
      (suffix A hA hk y : Ambient m) := by
  rw [← levelChart_representative A M J hA hk hcut]
  exact (levelChart A M J hA hk hcut).projects _

include hcut in
/-- The identity is pointwise for every translate in the ambient space. -/
theorem project_levelLift_sub (t : Ambient m) (y : Fin (15*b+r-k) → ℤ) :
    (flag (columnMap A) k)ᗮ.starProjection (euclideanEmbedding (levelLift A M J k y) - t) =
      -(flag (columnMap A) k)ᗮ.starProjection t + (suffix A hA hk y : Ambient m) := by
  rw [map_sub, project_levelLift A M J hA hk hcut, sub_eq_add_neg, add_comm]

/-- An arbitrary projected lattice tuple can be read by dropping its prefix.
No real inverse of the suffix enumeration is evaluated by the program. -/
theorem levelChart_representative_projectedPoint (x : Fin (15*b+r) → ℤ) :
    ((levelChart A M J hA hk hcut).representative
      (ChartBasis.projectedPoint (columnMap A) k x) : Ambient m) =
      euclideanEmbedding (levelLift A M J k (ChartBasis.suffixCoeffs hk x)) := by
  rw [← levelChart_representative A M J hA hk hcut, suffix,
    ← ChartBasis.suffixEquiv_symm_projectedPoint (columnMap A) (columnMap_injective A hA) hk,
    AddEquiv.apply_symm_apply]

variable (target : Fin m → ℚ) (y : Fin (15*b+r-k) → ℤ)

include hcut in
/-- The signed suffix residual used by the GPV chart weight. -/
theorem levelChart_suffixShift :
    euclideanEmbedding (suffixShift (levelMatrix A M J) k target y) =
      -(flag (columnMap A) k)ᗮ.starProjection (euclideanEmbedding target) +
        (suffix A hA hk y : Ambient m) := by
  rw [suffixShift_level A M J hcut]
  exact embed_suffixShift A hA hk target y

/-- Rational computation of the ambient vector inside the chart isometry. -/
theorem levelChart_prefixShift :
    euclideanEmbedding (prefixShift (levelMatrix A M J) k target y) =
      (flag (columnMap A) k).starProjection
        (((levelChart A M J hA hk hcut).representative (suffix A hA hk y) : Ambient m) -
          euclideanEmbedding target) := by
  rw [prefixShift, embed_projectOn, level_flag, displacement_eq, map_sub,
    levelChart_representative, levelLift_eq]

theorem levelChart_prefixCenter (i : Fin k) (z : Fin k → ℤ) :
    GPVChart.prefixCenter (levelChart A M J hA hk hcut) (euclideanEmbedding target)
      (suffix A hA hk y) i z = (levelCenter A M J hk target y i z : ℝ) :=
  prefixCenter_eq _ hk _ (levelChart_prefixVector A M J hA hk hcut) _ _ _
    (levelChart_representative A M J hA hk hcut y) i z

theorem levelChart_prefixWidth_sq {s : ℝ} {Q : ℚ} (hs : s ^ 2 = (Q : ℝ)) (i : Fin k) :
    GPVChart.prefixWidth (levelChart A M J hA hk hcut) s i ^ 2 =
      (levelWidthSq A M J hk Q i : ℝ) :=
  prefixWidth_sq _ hk _ (levelChart_prefixVector A M J hA hk hcut) hs i

/-- Additive shifts of the suffix are handled in the original integer coordinates. -/
theorem levelChart_prefixCenter_add (v : Fin (15*b+r-k) → ℤ) (i : Fin k) (z : Fin k → ℤ) :
    GPVChart.prefixCenter (levelChart A M J hA hk hcut) (euclideanEmbedding target)
      (suffix A hA hk v + suffix A hA hk y) i z =
        (levelCenter A M J hk target (v + y) i z : ℝ) := by
  rw [← map_add, levelChart_prefixCenter]

/-- The true sheared slice spans the fixed original flag. -/
theorem level_span :
    Submodule.span ℝ (slice (Shear.latticeGroup (transform (columnMap A) (Shear.T M J)))
      (flag (columnMap A) k) : Set (Ambient m)) = flag (columnMap A) k := by
  have h := ShortRank.span_slice_flag _ _ (Shear.coe_latticeGroup
    (transform (columnMap A) (Shear.T M J))) k
  rwa [Shear.flag_transform] at h

end

#print axioms levelMatrix
#print axioms levelLift
#print axioms levelCenter
#print axioms levelWidthSq
#print axioms levelMatrix_eq
#print axioms levelMatrix_independent
#print axioms columnMap_levelMatrix
#print axioms level_flag
#print axioms levelPoint_eq
#print axioms levelLift_eq
#print axioms levelLift_depth
#print axioms suffixShift_level
#print axioms levelWidthSq_pos

-- The geometric abbreviations and their comparison theorems.
#print axioms suffix
#print axioms levelChart
#print axioms prefixVector_directions
#print axioms sheared_prefixVector
#print axioms levelChart_prefixVector
#print axioms levelChart_ambientBasis
#print axioms levelChart_representative
#print axioms levelChart_split
#print axioms project_levelLift
#print axioms project_levelLift_sub
#print axioms levelChart_representative_projectedPoint
#print axioms levelChart_suffixShift
#print axioms levelChart_prefixShift
#print axioms levelChart_prefixCenter
#print axioms levelChart_prefixWidth_sq
#print axioms levelChart_prefixCenter_add
#print axioms level_span

end CVPRelease.RationalChart
