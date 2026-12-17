import ExactCVP.ReleaseProjector
import ExactCVP.ReleaseTiny
import ReleaseSpec

/-!
# The invariant before a rectangular SVP query

The index counts the inequalities already established. At each earlier cut
the inequality concerns every nonzero integer tuple of the projected matrix.
The transfer argument also covers redundant presentations of the lattice.
-/

namespace CVPRelease.FlagStep

open Spec CVPBase CVPBase.Distance RationalChart
open Projector (image squares)

variable {m n k l : ℕ} {A B : Basis m n}

/-- The first `k` inequalities in the public rational reduction criterion. -/
def Partial (A : Basis m n) (k : ℕ) : Prop :=
  ∀ i : Fin n, i.val < k → ∀ z : Coeff (n - i.val), z ≠ 0 →
    squares A i ≤ 4 * squared (image A i.val) 0 z

theorem partial_zero (A : Basis m n) : Partial A 0 :=
  fun _ h => (Nat.not_lt_zero _ h).elim

theorem Partial.mono (h : Partial A k) (hl : l ≤ k) : Partial A l :=
  fun j hj => h j (hj.trans_le hl)

theorem partial_full_iff (A : Basis m n) : Partial A n ↔ Projector.Reduced A :=
  ⟨fun h i => h i i.isLt, fun h i _ => h i⟩

theorem Partial.succ {i : Fin n} (h : Partial A i.val)
    (next : ∀ z : Coeff (n - i.val), z ≠ 0 →
      squares A i ≤ 4 * squared (image A i.val) 0 z) :
    Partial A (i.val + 1) := by
  intro j hj
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | hj
  · exact h j hj
  · rwa [Fin.ext hj]

/-- These are exactly the two preconditions of `Spec.ExactSVP` on the
rectangular rational query, including the last one-column query. -/
theorem query_legal (hA : LinearIndependent ℚ A.col) (i : Fin n) :
    0 < n - i.val ∧ LinearIndependent ℚ (image A i.val).col :=
  ⟨Nat.sub_pos_of_lt i.isLt, Projector.image_independent A hA i.val⟩

/-- Specializing the solver uses the actual projected input bits and the
same rate witness for every ambient dimension, width, and cut. -/
theorem query_trials {S : LinftySVP.Algorithm.Program} {ρ : ℝ} (hS : ExactSVP S ρ) :
    ∃ T : CVP.Parameters.Cost, CVP.Parameters.HasRate T ρ ∧
      ∀ {m n : ℕ} (A : Basis m n), LinearIndependent ℚ A.col → ∀ i : Fin n,
        let Q := image A i.val
        Trial S (svpBits Q) (T (n - i.val) (svpBits Q).length) (fun _ => True)
          (fun u => ∃ z, Stores u (answer z) ∧ Shortest Q z) := by
  obtain ⟨T, rate, solve⟩ := hS
  refine ⟨T, rate, ?_⟩
  intro m n A hA i
  exact solve _ _ _ (query_legal hA i).1 (query_legal hA i).2

/-- Even the zero point, when represented by nonzero coefficients on one
side, has a nonzero representative on the other side. Equal widths matter. -/
theorem nonzero_representative (same : columnLattice B = columnLattice A)
    {z : Coeff n} (hz : z ≠ 0) :
    ∃ y : Coeff n, y ≠ 0 ∧ latticeMap A y = latticeMap B z := by
  have hm : latticeMap B z ∈ columnLattice A := by
    rw [← same]
    exact mem_columnLattice.mpr ⟨z, rfl⟩
  obtain ⟨y, hy⟩ := mem_columnLattice.mp hm
  by_cases h : y = 0
  · subst y
    rw [map_zero] at hy
    by_contra hn
    have ha : LinearIndependent ℚ A.col := by
      apply latticeMap_injective_iff.mp
      apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      exact by_contra fun hne => hn ⟨x, hne, hx.trans hy⟩
    obtain ⟨U, hu, coord⟩ := (columnLattice_eq_iff_unimodular ha).mp same
    exact hz ((injective_iff_map_eq_zero _).mp
      (latticeMap_injective_iff.mpr (Tiny.change_independent ha coord hu)) z hy.symm)
  · exact ⟨y, h, hy⟩

theorem squared_eq_of_point_eq {x y : Coeff n} (h : latticeMap A x = latticeMap B y)
    (t : Fin m → ℚ) : squared A t x = squared B t y := by
  change (∑ r, (latticeMap A x r - t r) ^ 2) = ∑ r, (latticeMap B y r - t r) ^ 2
  rw [h]

/-- The quotient at a cut is determined by the two integer lattices. -/
theorem image_lattice_eq (same : columnLattice B = columnLattice A)
    (hprefix : prefixLattice B k = prefixLattice A k) :
    columnLattice (image B k) = columnLattice (image A k) := by
  rw [Projector.columnLattice_image, Projector.columnLattice_image, same, hprefix]

/-- The given equalities suffice for transfer, with no independence premise. -/
theorem Partial.transfer (h : Partial A k) (same : columnLattice B = columnLattice A)
    (hprefix : ∀ i : Fin n, i.val < k → prefixLattice B i.val = prefixLattice A i.val)
    (lengths : ∀ i : Fin n, i.val < k → squares B i = squares A i) :
    Partial B k := by
  intro i hi z hz
  obtain ⟨y, hy, he⟩ := nonzero_representative (image_lattice_eq same (hprefix i hi)) hz
  rw [lengths i hi, ← squared_eq_of_point_eq he]
  exact h i hi y hy

/-- Every rational Gram–Schmidt vector survives the complete descending pass. -/
theorem gs_sizeReduce (A : Basis m n) : Exact.gs (sizeReduce A) = Exact.gs A := by
  funext j
  rw [Exact.gs_eq, rationalGS_sizeReduce, Exact.gs_eq]

theorem squares_sizeReduce (A : Basis m n) : squares (sizeReduce A) = squares A := by
  funext j
  rw [Projector.squares_eq, gsLengthSq_sizeReduce, Projector.squares_eq]

theorem image_lattice_sizeReduce (A : Basis m n) (k : ℕ) :
    columnLattice (image (sizeReduce A) k) = columnLattice (image A k) :=
  image_lattice_eq (columnLattice_sizeReduce A) (prefixLattice_sizeReduce A k)

/-- Size reduction preserves and reflects every partial certificate, even
after an arbitrary change that destroyed independence or failed to advance. -/
theorem partial_sizeReduce_iff (A : Basis m n) (k : ℕ) :
    Partial (sizeReduce A) k ↔ Partial A k := by
  constructor
  · exact fun h => h.transfer (columnLattice_sizeReduce A).symm
      (fun i _ => (prefixLattice_sizeReduce A i.val).symm)
      (fun i _ => congrFun (squares_sizeReduce A).symm i)
  · exact fun h => h.transfer (columnLattice_sizeReduce A)
      (fun i _ => prefixLattice_sizeReduce A i.val)
      (fun i _ => congrFun (squares_sizeReduce A) i)

theorem reduced_sizeReduce_iff (A : Basis m n) :
    Projector.Reduced (sizeReduce A) ↔ Projector.Reduced A := by
  rw [← partial_full_iff, ← partial_full_iff, partial_sizeReduce_iff]

end CVPRelease.FlagStep
