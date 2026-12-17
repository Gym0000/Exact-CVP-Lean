import ExactCVP.ReleaseIsometrySpan
import GDD.External.SD16.Isolation

/-!
# Rectangular rational queries for SD16 kernels

The rational matrix is formed in the original ambient dimension. Its integer
points agree with those of the SD16 change of basis under the one fixed
isometry for the input. In particular the comparison of any two scores is
independent of how orthonormal coordinates were chosen.
-/

namespace CVPRelease.Isometry

open GDD.Lattice GDD.External GDD.External.SD16
open CVP.FixedMoves
open CVPBase.Distance
open scoped Matrix

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
  (D : Matrix (Fin n) (Fin n) ℤ)

/-- A nonsingular integer coordinate change preserves rational column independence. -/
theorem queryMatrix_independent (hA : LinearIndependent ℚ A.col) (hd : D.det ≠ 0) :
    LinearIndependent ℚ (A * (Int.castRingHom ℚ).mapMatrix D).col := by
  have hdet : ((Int.castRingHom ℚ).mapMatrix D).det ≠ 0 := by
    rw [← RingHom.map_det]
    change (D.det : ℚ) ≠ 0
    exact_mod_cast hd
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  apply Matrix.mulVec_injective_iff.mp
  intro x y h
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h
  exact (Matrix.mulVec_injective_iff_isUnit.mpr hu) (Matrix.mulVec_injective_iff.mpr hA h)

/-- Evaluating the query is exactly the given integer change of coefficients. -/
theorem queryMatrix_point (c : Coeff n) :
    point (A * (Int.castRingHom ℚ).mapMatrix D) c = point A (D *ᵥ c) := by
  have hcast : (Int.castRingHom ℚ).mapMatrix D *ᵥ (fun j => (c j : ℚ)) =
      fun j => ((D *ᵥ c) j : ℚ) :=
    funext fun j => ((Int.castRingHom ℚ).map_mulVec D c j).symm
  rw [point, point, ← Matrix.mulVec_mulVec, hcast]

theorem queryMatrix_squared (c : Coeff n) :
    squared (A * (Int.castRingHom ℚ).mapMatrix D) 0 c = squared A 0 (D *ᵥ c) := by
  apply Rat.cast_injective (α := ℝ)
  rw [← point_norm_sq, ← point_norm_sq, queryMatrix_point]

variable (hA : LinearIndependent ℚ A.col)

/-- All query points lie in the same real span as the original lattice. -/
theorem queryMatrix_point_mem (c : Coeff n) :
    point (A * (Int.castRingHom ℚ).mapMatrix D) c ∈ columnSpan A := by
  rw [queryMatrix_point]
  exact point_mem_columnSpan A _

/-- The fixed isometry takes the queried point to the corresponding changed-basis point. -/
theorem spanIsometry_queryMatrix (hd : D.det ≠ 0) (c : Coeff n) :
    spanIsometry A hA
      ⟨point (A * (Int.castRingHom ℚ).mapMatrix D) c, queryMatrix_point_mem A D c⟩ =
      (changeBasis (basis A hA) D hd).point c := by
  rw [changeBasis_point, ← spanIsometry_point]
  exact congrArg (spanIsometry A hA) (Subtype.ext (queryMatrix_point A D c))

theorem changeBasis_point_norm_sq (hd : D.det ≠ 0) (c : Coeff n) :
    ‖(changeBasis (basis A hA) D hd).point c‖ ^ 2 =
      (squared (A * (Int.castRingHom ℚ).mapMatrix D) 0 c : ℝ) := by
  rw [changeBasis_point, basis_point_norm_sq, queryMatrix_squared]

/-- Non-strict comparisons preserve all ties. -/
theorem queryMatrix_squared_le_iff (hd : D.det ≠ 0) (c a : Coeff n) :
    squared (A * (Int.castRingHom ℚ).mapMatrix D) 0 c ≤
      squared (A * (Int.castRingHom ℚ).mapMatrix D) 0 a ↔
    ‖(changeBasis (basis A hA) D hd).point c‖ ≤
      ‖(changeBasis (basis A hA) D hd).point a‖ := by
  rw [← Rat.cast_le (K := ℝ), ← changeBasis_point_norm_sq A D hA hd,
    ← changeBasis_point_norm_sq A D hA hd, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]

/-- A coefficient minimum tests every nonzero lattice point exactly once. -/
theorem isShortest_point_iff (B : Basis n) (c : Coeff n) :
    IsShortest B.points (B.point c) ↔
      c ≠ 0 ∧ ∀ a : Coeff n, a ≠ 0 → ‖B.point c‖ ≤ ‖B.point a‖ := by
  constructor
  · intro h
    exact ⟨(point_ne_zero_iff B c).mp h.ne_zero, fun a ha =>
      h.minimal _ (B.point_mem a) ((point_ne_zero_iff B a).mpr ha)⟩
  · rintro ⟨hc, hmin⟩
    refine ⟨B.point_mem c, (point_ne_zero_iff B c).mpr hc, ?_⟩
    intro v hv hv₀
    obtain ⟨a, rfl⟩ := B.mem_points_iff.mp hv
    exact hmin a ((point_ne_zero_iff B a).mp hv₀)

/-- Exact SVP transfer for an arbitrary nonsingular integer change of coordinates. -/
theorem queryMatrix_shortest_iff (hd : D.det ≠ 0) (c : Coeff n) :
    let Q := A * (Int.castRingHom ℚ).mapMatrix D
    (c ≠ 0 ∧ ∀ a : Coeff n, a ≠ 0 → squared Q 0 c ≤ squared Q 0 a) ↔
      IsShortest (changeBasis (basis A hA) D hd).points ((basis A hA).point (D *ᵥ c)) := by
  dsimp only
  rw [← changeBasis_point (basis A hA) D hd c, isShortest_point_iff]
  simp only [queryMatrix_squared_le_iff A D hA hd]

end CVPRelease.Isometry
