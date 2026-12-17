import ExactCVP.ReleaseProjectionBitsSuffix

/-!
# Endpoint and reduced-field checks

The rectangular example has nonorthogonal columns and a target outside
their span. Its nonzero full residual checks the distinction between
discarding all columns and discarding all ambient coordinates.
-/

namespace CVPRelease.ProjectionBits

open Spec Spine CVPBase RationalChart
open scoped Matrix

variable {m n B : ℕ} (A : Basis m n) (t : Fin m → ℚ)

/-- No width is lost at the empty cut, even without independence. -/
theorem zero_cut (ha : ∀ i j, Fits B (A i j)) (ht : ∀ i, Fits B (t i)) :
    (∀ i, Fits B (projectOff A 0 t i)) ∧
    ∀ j i, Fits B (projectOff A 0 (A.col j) i) := by
  simp only [projectOff_zero]
  exact ⟨ht, fun j i => ha i j⟩

/-- At the full cut every column vanishes. Exactly the targets in the
rational span vanish as well. -/
theorem full_cut :
    (∀ j, projectOff A n (A.col j) = 0) ∧
    (projectOff A n t = 0 ↔ t ∈ rationalSpan (columnLattice A)) := by
  refine ⟨fun j => projectOff_col_zero A j.isLt, ?_⟩
  rw [projectOff_eq, prefixLattice_of_le A le_rfl, ← LinearMap.mem_ker, ker_projectAway]

/-- With no input fields the bound also works at width zero, including
the squared norm of the empty vector. -/
theorem empty_case (C : Basis 0 0) (x : Fin 0 → ℚ) :
    poly 0 0 0 = 2 ∧ Fits (poly 0 0 0) (projectOff C 0 x ⬝ᵥ projectOff C 0 x) :=
  ⟨rfl, projectOff_sq_fits linearIndependent_empty_type (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) le_rfl⟩

-- The two columns are (1/2, 1, 0) and (1, 0, 1/2).
private def testBasis : Basis 3 2 :=
  fun r j => match r.val, j.val with
    | 0, 0 | 2, 1 => ⟨1, 2, by decide, by decide⟩
    | 0, 1 | 1, 0 => Exact.integer 1
    | _, _ => Exact.zero

private def testTarget (r : Fin 3) : ℚ :=
  match r.val with
  | 0 => ⟨1, 3, by decide, by decide⟩
  | 1 => ⟨-1, 4, by decide, by decide⟩
  | _ => Exact.zero

/-- Inspect the actual reduced results at the empty, interior and full cut.
The second GS squared length is also computed on the projected suffix. -/
theorem rectangular_values :
    let p := projectOff testBasis 1 testTarget
    let q := projectOff testBasis 2 testTarget
    projectOff testBasis 0 testTarget 1 = ⟨-1, 4, by decide, by decide⟩ ∧
    p 0 = ⟨11, 30, by decide, by decide⟩ ∧
    p 1 = ⟨-11, 60, by decide, by decide⟩ ∧
    p 2 = 0 ∧
    q 0 = ⟨11, 126, by decide, by decide⟩ ∧
    q 1 = ⟨-11, 252, by decide, by decide⟩ ∧
    q 2 = ⟨-11, 63, by decide, by decide⟩ ∧
    projectOff (suffixBasis testBasis (by decide : 1 ≤ 2)) 1 p 1 =
      ⟨-11, 252, by decide, by decide⟩ ∧
    Exact.lengthSq testBasis 1 = ⟨21, 20, by decide, by decide⟩ ∧
    Exact.lengthSq (suffixBasis testBasis (by decide : 1 ≤ 2)) 0 =
      ⟨21, 20, by decide, by decide⟩ := by
  decide

/-- Three bits per input magnitude suffice. At the full cut one reduced
denominator needs eight bits, and the general theorem still applies. -/
theorem outside_span :
    LinearIndependent ℚ testBasis.col ∧
    testTarget ∉ rationalSpan (columnLattice testBasis) ∧
    ¬ Fits 7 (projectOff testBasis 2 testTarget 1) ∧
    Fits 8 (projectOff testBasis 2 testTarget 1) ∧
    ∀ k ≤ 2, ∀ r, Fits (poly 3 2 3) (projectOff testBasis k testTarget r) := by
  have hA : LinearIndependent ℚ testBasis.col := by
    rw [linearIndependent_iff_gsLengthSq_pos]
    intro j
    rw [← Exact.lengthSq_eq]
    fin_cases j <;> decide
  have ha : ∀ i j, Fits 3 (testBasis i j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> unfold Fits <;> decide
  have ht : ∀ i, Fits 3 (testTarget i) := by
    intro i
    fin_cases i <;> unfold Fits <;> decide
  refine ⟨hA, ?_, ?_, ?_, (bounds hA ha ht).target⟩
  · intro h
    have hz := (full_cut testBasis testTarget).2.mpr h
    exact (by decide : projectOff testBasis 2 testTarget 0 ≠ 0) (congrFun hz 0)
  · unfold Fits
    decide
  · unfold Fits
    decide

#print axioms testBasis
#print axioms testTarget
#print axioms zero_cut
#print axioms full_cut
#print axioms empty_case
#print axioms rectangular_values
#print axioms outside_span

end CVPRelease.ProjectionBits
