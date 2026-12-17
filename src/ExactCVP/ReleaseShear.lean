import CVP.CircleKeys
import CVP.FlagBasis
import Mathlib
import ExactCVP.ReleaseShearBasis
import ExactCVP.ReleaseShearProjection

/-!
# A uniform integer basis for the circular levels

For a fixed binary matrix `M`, the family `T M j` has diagonal powers of two
on the first fifteen blocks and the identity on the suffix. The upper right
block is the same integer lift of `M` at every level, including level zero.

* `applyT_eq` and `shear_mulVec` specify the action on integer coefficients.
* `levelBasis_apply` identifies the matrix columns as an integer basis of the kernel.
* `circular_level` collects the lattice, flag, Gram–Schmidt and projection identities.
* `circular_level_basis` identifies the subgroup inside an injectively presented lattice.
-/

namespace CVPRelease.Shear

open CVP.BinaryFiber CVP.CircleKeys CVP.FlagBasis
open InnerProductSpace
open scoped Matrix

variable {d m : ℕ}

/-- With no upper rows the matrix is the identity at every depth. -/
theorem T_aux (M : Maps (15*0) m) (j : ℕ) : T M j = 1 := by
  ext r c
  cases r using Fin.addCases with
  | left i => exact Fin.elim0 i
  | right k =>
    cases c using Fin.addCases with
    | left i => exact Fin.elim0 i
    | right l =>
      rw [T_right_right]
      simp [Matrix.one_apply, eq_comm]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : (Fin (15*d+m) → ℝ) →ₗ[ℝ] E) (M : Maps (15*d) m) (j : ℕ)

/-- At the root even a nontrivial binary lift generates the full lattice. -/
theorem lattice_root : lattice (transform B (T M 0)) = lattice B := by
  rw [lattice_eq_level, level_zero]
  ext x
  simp [lattice]

theorem lattice_next_subset :
    lattice (transform B (T M (j+1))) ⊆ lattice (transform B (T M j)) := by
  rw [lattice_eq_level, lattice_eq_level]
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, next_le (e d m) M j hz, rfl⟩

/-- All identities use the same matrix, with no rank or ambient dimension hypothesis. -/
theorem circular_level :
    (T M j).IsUpperTriangular ∧
    (∀ i, T M j i i = factor d j (order d m i)) ∧
    Set.range (T M j).mulVec = (level (e d m) M j : Set (Fin (15*d+m) → ℤ)) ∧
    lattice (transform B (T M j)) =
      {x | ∃ z ∈ level (e d m) M j, B (fun i => (z i : ℝ)) = x} ∧
    (∀ k : ℕ, flag (transform B (T M j)) k = flag B k) ∧
    (∀ i, gramSchmidt ℝ (column (transform B (T M j))) i =
      (factor d j (order d m i) : ℝ) • gramSchmidt ℝ (column B) i) ∧
    ∀ k : ℕ, 15*d ≤ k →
      project B k '' lattice (transform B (T M j)) = project B k '' lattice B ∧
      ∀ y : E, (fun x => project B k (x - y)) '' lattice (transform B (T M j)) =
        (fun x => project B k (x - y)) '' lattice B :=
  ⟨T_isUpperTriangular M j, T_diag M j, range_mulVec M j, lattice_eq_level B M j,
    flag_transform B M j, gramSchmidt_transform B M j,
    fun _ hk => ⟨project_lattice B M j hk, project_lattice_sub B M j hk⟩⟩

/-- The new columns give the exact indexed subgroup of the original lattice. -/
theorem circular_level_basis (hB : Function.Injective B) :
    Function.Injective (transform B (T M j)) ∧
    latticeGroup (transform B (T M j)) =
      (level ((coords B hB).trans (e d m)) M j).map (latticeGroup B).subtype ∧
    (latticeGroup (transform B (T M j))).relIndex (latticeGroup B) = 2^(blocks j * d) ∧
    ∀ i, (ambientBasis M j B hB i : E) = column (transform B (T M j)) i :=
  ⟨transform_T_injective B M j hB, latticeGroup_eq_level B M j hB,
    relIndex_transform M j B hB, ambientBasis_apply M j B hB⟩

end CVPRelease.Shear
