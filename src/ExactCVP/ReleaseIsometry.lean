import GDD.Lattice.Basic
import GDD.External.SD16.KernelRational
import GDD.External.SD16.Isolation
import CVP.ListCard
import Mathlib
import ExactCVP.ReleaseIsometryQuery

/-!
# Exact SVP transfer for rectangular rational inputs

`basis A hA` and `spanIsometry A hA` give fixed real coordinates for the analysis.
`kernelQuery_correct` applies to every accepted SD16 coordinate change, including
at composite moduli. The query always has the same number of rows as `A`.
`exists_isometry` packages the construction and all query guarantees together.
-/

namespace CVPRelease.Isometry

open GDD.Lattice GDD.External GDD.External.SD16
open CVP.FixedMoves
open CVPBase.Distance
open scoped Matrix

variable {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)

/-- Intrinsic coordinates preserve both the ambient norm and the rational squared length. -/
theorem exists_basis (hA : LinearIndependent ℚ A.col) :
    ∃ B : Basis n, ∀ x : Coeff n,
      ‖B.point x‖ ^ 2 = (squared A 0 x : ℝ) ∧ ‖B.point x‖ = ‖point A x‖ :=
  ⟨basis A hA, fun x => ⟨basis_point_norm_sq A hA x, basis_point_norm A hA x⟩⟩

variable (hA : LinearIndependent ℚ A.col)

section Accepted
variable [NeZero p] {z : GFH.Residues n p} {D : Matrix (Fin n) (Fin n) ℤ}

include hA in
/-- No primality or pivot condition beyond the acceptance of this change is needed. -/
theorem kernelChange_independent (hD : kernelChange z = some D) :
    LinearIndependent ℚ (A * (Int.castRingHom ℚ).mapMatrix D).col :=
  queryMatrix_independent A D hA (kernelChange_det_ne_zero hD)

/-- Every kernel point has coordinates in the accepted basis. -/
theorem kernelChange_mem_iff (B : Basis n) (hD : kernelChange z = some D) (w : E n) :
    w ∈ kernelLattice B z ↔ ∃ c : Coeff n, B.point (D *ᵥ c) = w := by
  rw [← kernelBasis_correct B hD (kernelChange_det_ne_zero hD), Basis.mem_points_iff]
  simp only [changeBasis_point]

/-- The same span isometry identifies the rectangular query lattice with the kernel. -/
theorem spanIsometry_mem_kernelLattice_iff (hD : kernelChange z = some D) (x : columnSpan A) :
    spanIsometry A hA x ∈ kernelLattice (basis A hA) z ↔
      (x : Ambient m) ∈ lattice (A * (Int.castRingHom ℚ).mapMatrix D) := by
  rw [kernelChange_mem_iff _ hD]
  constructor
  · rintro ⟨c, hc⟩
    rw [← spanIsometry_point] at hc
    exact ⟨c, (queryMatrix_point A D c).trans
      (congrArg Subtype.val ((spanIsometry A hA).injective hc))⟩
  · rintro ⟨c, hc⟩
    rw [queryMatrix_point] at hc
    exact ⟨c, (spanIsometry_point A hA _).symm.trans
      (congrArg (spanIsometry A hA) (Subtype.ext hc))⟩

/-- Exact equivalence for each reply, including every tied minimum. -/
theorem kernelChange_shortest_iff (hD : kernelChange z = some D) (c : Coeff n) :
    let Q := A * (Int.castRingHom ℚ).mapMatrix D
    (c ≠ 0 ∧ ∀ a : Coeff n, a ≠ 0 → squared Q 0 c ≤ squared Q 0 a) ↔
      IsShortest (kernelLattice (basis A hA) z) ((basis A hA).point (D *ᵥ c)) := by
  have hd := kernelChange_det_ne_zero hD
  rw [← kernelBasis_correct (basis A hA) hD hd]
  exact queryMatrix_shortest_iff A D hA hd c

/-- Conversely, every geometric shortest vector lifts to a unique rational-query reply. -/
theorem isShortest_iff_existsUnique_coeff (hD : kernelChange z = some D) (w : E n) :
    let Q := A * (Int.castRingHom ℚ).mapMatrix D
    IsShortest (kernelLattice (basis A hA) z) w ↔
      ∃! c : Coeff n, (basis A hA).point (D *ᵥ c) = w ∧
        c ≠ 0 ∧ ∀ a : Coeff n, a ≠ 0 → squared Q 0 c ≤ squared Q 0 a := by
  constructor
  · intro hw
    obtain ⟨c, rfl⟩ := (kernelChange_mem_iff _ hD w).mp hw.mem
    refine ⟨c, ⟨rfl, (kernelChange_shortest_iff A hA hD c).mpr hw⟩, ?_⟩
    intro a ha
    apply (changeBasis (basis A hA) D (kernelChange_det_ne_zero hD)).point_injective
    rw [changeBasis_point, changeBasis_point]
    exact ha.1
  · rintro ⟨c, ⟨rfl, hc⟩, _⟩
    exact (kernelChange_shortest_iff A hA hD c).mp hc

end Accepted

/-- Combined contract for a positive modulus and any accepted integer matrix. -/
theorem kernelQuery_correct (hp : 0 < p) {z : GFH.Residues n p}
    {D : Matrix (Fin n) (Fin n) ℤ} (hD : kernelChange z = some D) :
    let Q := A * (Int.castRingHom ℚ).mapMatrix D
    LinearIndependent ℚ Q.col ∧
      ∀ c : Coeff n, (c ≠ 0 ∧ ∀ a : Coeff n, a ≠ 0 → squared Q 0 c ≤ squared Q 0 a) ↔
        IsShortest (kernelLattice (basis A hA) z) ((basis A hA).point (D *ᵥ c)) := by
  let : NeZero p := ⟨hp.ne'⟩
  exact ⟨kernelChange_independent A hA hD, kernelChange_shortest_iff A hA hD⟩

/-- One choice of real coordinates for the input works simultaneously for all queries.
This includes the empty family of columns. -/
theorem exists_isometry :
    ∃ (B : Basis n) (e : columnSpan A ≃ₗᵢ[ℝ] E n),
      (∀ j, e (spanBasis A hA j) = B.realBasis j) ∧
      (∀ x : Coeff n, e (spanPoint A x) = B.point x) ∧
      (∀ x : Coeff n, ‖B.point x‖ ^ 2 = (squared A 0 x : ℝ)) ∧
      (∀ x : Coeff n, ‖B.point x‖ = ‖point A x‖) ∧
      ∀ (p : ℕ), 0 < p → ∀ (z : GFH.Residues n p) (D : Matrix (Fin n) (Fin n) ℤ),
        kernelChange z = some D →
        let Q := A * (Int.castRingHom ℚ).mapMatrix D
        LinearIndependent ℚ Q.col ∧
          ∀ c : Coeff n, (c ≠ 0 ∧ ∀ a : Coeff n, a ≠ 0 → squared Q 0 c ≤ squared Q 0 a) ↔
            IsShortest (kernelLattice B z) (B.point (D *ᵥ c)) :=
  ⟨basis A hA, spanIsometry A hA, spanIsometry_basis A hA, spanIsometry_point A hA,
    basis_point_norm_sq A hA, basis_point_norm A hA,
    fun _ hp _ _ hD => kernelQuery_correct A hA hp hD⟩

end CVPRelease.Isometry
