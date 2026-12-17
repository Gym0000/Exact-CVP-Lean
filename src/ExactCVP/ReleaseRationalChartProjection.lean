import ExactCVP.ReleaseRationalChartGeometry

/-!
# Rational projections at an arbitrary prefix cut

The reverse center does not need a projection algorithm. The formulas here
also compute the two components of the shifted lift, so both the suffix
point and the shift used by the prefix Gaussian have rational witnesses.
-/

namespace CVPRelease.RationalChart

open CVP.FixedMoves (Ambient)
open CVP.FlagBasis CVPBase
open scoped InnerProductSpace Matrix

variable {m n d : ℕ} (C : Matrix (Fin m) (Fin n) ℚ)

/-- Subtract the Gram–Schmidt components before the cut. -/
def projectOff (d : ℕ) (x : Fin m → ℚ) : Fin m → ℚ :=
  let t := Exact.table C d
  let a := Exact.tabulate fun i : Fin n =>
    if i.val < d then Exact.div (Exact.dot (t i) x) (Exact.dot (t i) (t i)) else Exact.zero
  Exact.tabulate fun r =>
    Exact.sub (x r) (Exact.sum n fun i => Exact.mul (a i) (t i r))

/-- Component in the real flag, computed in the ambient row coordinates. -/
def projectOn (d : ℕ) (x : Fin m → ℚ) : Fin m → ℚ :=
  let y := projectOff C d x
  fun r => Exact.sub (x r) (y r)

/-- Integer suffix coordinates specify a lift with zero prefix. -/
def suffixLift (d : ℕ) (y : Fin (n-d) → ℤ) : Fin m → ℚ :=
  Exact.point C (ChartBasis.concat n (fun _ : Fin d => 0) y)

/-- Signed displacement of the lift from an arbitrary rational target. -/
def displacement (d : ℕ) (target : Fin m → ℚ) (y : Fin (n-d) → ℤ) : Fin m → ℚ :=
  Exact.tabulate fun r => Exact.sub (suffixLift C d y r) (target r)

/-- The shifted projected point used in the suffix weight. -/
def suffixShift (d : ℕ) (target : Fin m → ℚ) (y : Fin (n-d) → ℤ) : Fin m → ℚ :=
  projectOff C d (displacement C d target y)

/-- The ambient prefix shift used by the conditional Gaussian. -/
def prefixShift (d : ℕ) (target : Fin m → ℚ) (y : Fin (n-d) → ℤ) : Fin m → ℚ :=
  projectOn C d (displacement C d target y)

theorem projectOff_eq (d : ℕ) (x : Fin m → ℚ) :
    projectOff C d x = projectAway (rationalSpan (prefixLattice C d)) x := by
  let s := Finset.univ.filter (fun i : Fin n => i.val < d)
  have hs : {i : Fin n | i.val < d} = (s : Set (Fin n)) := by
    ext i
    simp [s]
  rw [← prefixSpan_rationalGS, prefixSpan, hs,
    projectAway_orthogonal_family _ s (fun _ _ _ _ h => rationalGS_orthogonal C h),
    orthogonalResidual]
  funext r
  rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_filter]
  simp only [projectOff, Exact.tabulate_eq, Exact.sub_eq, Exact.sum_eq, Exact.mul_eq,
    Exact.div_eq, Exact.dot_eq, Exact.zero_eq, dotComponent, Pi.smul_apply, smul_eq_mul]
  refine congrArg (x r - ·) (Finset.sum_congr rfl fun i _ => ?_)
  by_cases h : i.val < d
  · rw [ite_eq_left h, ite_eq_left h, Exact.table_eq C d i h]
  · rw [ite_eq_right h, ite_eq_right h, zero_mul]

theorem flag_eq_euclideanSpan (d : ℕ) :
    flag (columnMap C) d = euclideanSpan (prefixLattice C d) := by
  have hc : column (columnMap C) = euclideanEmbedding ∘ C.col := funext (columnMap_column C)
  rw [flag, hc, euclideanSpan, prefixLattice, prefixSpan, Submodule.map_span,
    Submodule.span_span_of_tower, Set.image_image]
  rfl

theorem embed_projectOff (d : ℕ) (x : Fin m → ℚ) :
    euclideanEmbedding (projectOff C d x) =
      (flag (columnMap C) d)ᗮ.starProjection (euclideanEmbedding x) := by
  rw [projectOff_eq, euclideanEmbedding_projectAway, flag_eq_euclideanSpan]

theorem embed_projectOn (d : ℕ) (x : Fin m → ℚ) :
    euclideanEmbedding (projectOn C d x) =
      (flag (columnMap C) d).starProjection (euclideanEmbedding x) := by
  have h : projectOn C d x = x - projectOff C d x := funext fun _ => Exact.sub_eq _ _
  rw [h, map_sub, embed_projectOff, Submodule.starProjection_orthogonal_val, sub_sub_cancel]

theorem embed_suffixLift (d : ℕ) (y : Fin (n-d) → ℤ) :
    euclideanEmbedding (suffixLift C d y) =
      Shear.evalInt (columnMap C) (ChartBasis.concat n (0 : Fin d → ℤ) y) :=
  (evalInt_eq C _).symm

theorem displacement_eq (d : ℕ) (target : Fin m → ℚ) (y : Fin (n-d) → ℤ) :
    displacement C d target y = suffixLift C d y - target := by
  rw [displacement, Exact.tabulate_eq]
  exact funext fun _ => Exact.sub_eq _ _

variable (hC : LinearIndependent ℚ C.col) (hd : d ≤ n)

/-- The projected rational lift is exactly the chart's suffix enumeration. -/
theorem embed_suffixPoint (y : Fin (n-d) → ℤ) :
    euclideanEmbedding (projectOff C d (suffixLift C d y)) =
      (ChartBasis.suffixEquiv (columnMap C) (columnMap_injective C hC) hd y : Ambient m) := by
  rw [embed_projectOff, embed_suffixLift, ChartBasis.suffixEquiv_apply]

theorem embed_suffixShift (target : Fin m → ℚ) (y : Fin (n-d) → ℤ) :
    euclideanEmbedding (suffixShift C d target y) =
      -(flag (columnMap C) d)ᗮ.starProjection (euclideanEmbedding target) +
        (ChartBasis.suffixEquiv (columnMap C) (columnMap_injective C hC) hd y : Ambient m) := by
  rw [suffixShift, embed_projectOff, displacement_eq, map_sub, map_sub,
    ← embed_suffixPoint C hC hd, embed_projectOff, sub_eq_add_neg, add_comm]

/-- At the ordinary chart the integer suffix supplies the entire lift. -/
theorem data_representative (y : Fin (n-d) → ℤ) :
    ((ChartBasis.data (columnMap C) (columnMap_injective C hC) hd).representative
      (ChartBasis.suffixEquiv (columnMap C) (columnMap_injective C hC) hd y) : Ambient m) =
        euclideanEmbedding (suffixLift C d y) := by
  rw [ChartBasis.data_representative, ChartBasis.zeroPrefixLift_apply,
    AddEquiv.symm_apply_apply, embed_suffixLift]

/-- Direct specialization to the original ordered basis. -/
theorem data_prefixCenter (target : Fin m → ℚ) (y : Fin (n-d) → ℤ)
    (i : Fin d) (z : Fin d → ℤ) :
    GPVChart.prefixCenter (ChartBasis.data (columnMap C) (columnMap_injective C hC) hd)
      (euclideanEmbedding target)
      (ChartBasis.suffixEquiv (columnMap C) (columnMap_injective C hC) hd y) i z =
        (center C hd target (suffixLift C d y) i z : ℝ) :=
  prefixCenter_eq C hd (ChartBasis.data (columnMap C) (columnMap_injective C hC) hd)
    (ChartBasis.directions_single (columnMap C) (columnMap_injective C hC) hd) _ _ _
    (data_representative C hC hd y) i z

#print axioms projectOff
#print axioms projectOn
#print axioms suffixLift
#print axioms displacement
#print axioms suffixShift
#print axioms prefixShift
#print axioms projectOff_eq
#print axioms flag_eq_euclideanSpan
#print axioms embed_projectOff
#print axioms embed_projectOn
#print axioms embed_suffixLift
#print axioms displacement_eq
#print axioms embed_suffixPoint
#print axioms embed_suffixShift
#print axioms data_representative
#print axioms data_prefixCenter

end CVPRelease.RationalChart
