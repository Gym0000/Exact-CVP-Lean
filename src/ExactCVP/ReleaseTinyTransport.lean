import CVP.SmallRankGS
import CVPBase.Lattice.LLL
import ExactCVP.ReleaseWire
import Mathlib

/-!
# Integer transport for rectangular enumeration

The matrix stored by LLL points from the new coordinates to the old ones.
Its inverse over the integers is used in the proof for arbitrary competitors.
-/

namespace CVPRelease.Tiny

open Spec CVPBase CVPBase.Distance
open CVP.SmallRank (Adjacent triangular enumerateWith solveWith localRadius reduced_solution)

abbrev Change (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

variable {m n : ℕ} {B C : Basis m n} {U : Change n} (t : Fin m → ℚ)

/-- Apply a supplied integer coordinate transformation. -/
def push (U : Change n) (x : Coeff n) : Coeff n :=
  fun i => (List.ofFn fun j => U i j * x j).foldr (· + ·) 0

theorem push_eq (U : Change n) (x : Coeff n) : push U x = U.mulVec x := by
  funext i
  unfold push
  rw [← List.sum_eq_foldr, List.sum_ofFn]
  rfl

theorem push_inverse (hu : |U.det| = 1) (z : Coeff n) : push U (push U⁻¹ z) = z := by
  rw [push_eq, push_eq, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv U (Int.isUnit_iff_abs_eq.mpr hu), Matrix.one_mulVec]

theorem inverse_push (hu : |U.det| = 1) (z : Coeff n) : push U⁻¹ (push U z) = z := by
  rw [push_eq, push_eq, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul U (Int.isUnit_iff_abs_eq.mpr hu), Matrix.one_mulVec]

theorem push_injective (hu : |U.det| = 1) : Function.Injective (push U) :=
  Function.LeftInverse.injective (inverse_push hu)

/-- Supplying the actual change and equality of lattices already implies unimodularity. -/
theorem change_det (hb : LinearIndependent ℚ B.col) (same : columnLattice C = columnLattice B)
    (coord : C = B * U.map (Int.castRingHom ℚ)) : |U.det| = 1 := by
  obtain ⟨V, hv, e⟩ := (columnLattice_eq_iff_unimodular hb).mp same
  have he : U = V := by
    apply Matrix.ext_col
    intro j
    apply latticeMap_injective_iff.mpr hb
    exact congrArg (fun A => Matrix.col A j) (coord.symm.trans e)
  rwa [he]

theorem point_push (coord : C = B * U.map (Int.castRingHom ℚ)) (z : Coeff n) : latticeMap C z = latticeMap B (push U z) := by
  rw [coord, latticeMap_apply, latticeMap_apply, ← Matrix.mulVec_mulVec, push_eq]
  apply congrArg B.mulVec
  ext i
  simp [Matrix.mulVec, dotProduct]

theorem change_independent (hb : LinearIndependent ℚ B.col)
    (coord : C = B * U.map (Int.castRingHom ℚ)) (hu : |U.det| = 1) :
    LinearIndependent ℚ C.col := by
  apply latticeMap_injective_iff.mp
  intro x y e
  apply push_injective hu
  apply latticeMap_injective_iff.mpr hb
  rw [← point_push coord, ← point_push coord, e]

theorem squared_push (coord : C = B * U.map (Int.castRingHom ℚ)) (z : Coeff n) :
    squared B t (push U z) = squared C t z := by
  change (∑ i, (latticeMap B (push U z) i - t i) ^ 2) =
    ∑ i, (latticeMap C z i - t i) ^ 2
  rw [point_push coord]

theorem nearest_push_iff (coord : C = B * U.map (Int.castRingHom ℚ))
    (hu : |U.det| = 1) (z : Coeff n) :
    Nearest B t (push U z) ↔ Nearest C t z := by
  constructor
  · intro h y
    rw [← squared_push t coord, ← squared_push t coord]
    exact h _
  · intro h y
    conv_rhs => rw [← push_inverse hu y]
    rw [squared_push t coord, squared_push t coord]
    exact h _

/-- The imported enumeration on a changed basis covers every original minimizer.
The selected answer is mapped back using the very same change. -/
theorem transported_solution (hc : LinearIndependent ℚ C.col) (adj : Adjacent C)
    (coord : C = B * U.map (Int.castRingHom ℚ)) (hu : |U.det| = 1) :
    let T := triangular C t hc adj
    let xs := (enumerateWith T localRadius n 0).map (push U)
    xs.length = (∏ j ∈ Finset.range n, (2 * 2^(j/2) + 1)) ∧
    (∀ z, Nearest B t z → z ∈ xs) ∧
    ∃ a, solveWith T C t localRadius = some a ∧ Nearest B t (push U a) := by
  obtain ⟨len, cover, a, ha, near⟩ := reduced_solution C t hc adj
  refine ⟨(List.length_map ..).trans len, ?_, a, ha, (nearest_push_iff t coord hu a).mpr near⟩
  intro z hz
  refine List.mem_map.mpr ⟨push U⁻¹ z, cover _ ?_, push_inverse hu z⟩
  apply (nearest_push_iff t coord hu _).mp
  rwa [push_inverse hu]

/-- Exact specification at the concrete state returned by CVPBase. -/
theorem lll_solution (B : Basis m n) (hb : LinearIndependent ℚ B.col) :
    ∃ (s : LLLState m n) (_ : lll B = some s) (h : s.Reduced B),
      |s.change.det| = 1 ∧ s.swaps < lllFuel B ∧
      let T := triangular s.basis t h.independent h.adjacent
      ∃ a, solveWith T s.basis t localRadius = some a ∧ Nearest B t (push s.change a) := by
  obtain ⟨s, hs, h, hu, hf⟩ := lll_success B hb
  exact ⟨s, hs, h, hu, hf, (transported_solution t h.independent h.adjacent h.coordinates hu).2.2⟩

end CVPRelease.Tiny

