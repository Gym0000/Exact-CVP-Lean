/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Lattice.ReductionCriteria
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Adjacent column exchanges

All prefixes except the one between the two exchanged positions are
reindexed. The new residual in the earlier position splits into two
orthogonal terms. Both facts hold even with dependent columns.

Adapted from Yiming Gao, `LinftySVP/Layered/Proofs/C5/Arithmetic.lean`,
Apache-2.0. See `NOTICE.md`.
-/

@[expose] public section

namespace CVPBase
open scoped Matrix

variable {ι : Type*} {n k : ℕ} (A : Matrix ι (Fin n) ℚ) {i j : Fin n}

/-- Exchange two input columns without changing ambient coordinates. -/
def swapColumns (i j : Fin n) : Matrix ι (Fin n) ℚ :=
  A.submatrix id (Equiv.swap i j)

/-- A column of an exchanged matrix keeps its original value at the permuted index. -/
theorem swapColumns_col (i j a : Fin n) :
    (swapColumns A i j).col a = A.col (Equiv.swap i j a) := rfl

/-- A column exchange preserves the entire integer lattice. -/
theorem columnLattice_swapColumns (i j : Fin n) :
    columnLattice (swapColumns A i j) = columnLattice A :=
  columnLattice_reindex A (Equiv.swap i j)

/-- Independence is preserved under a column exchange. -/
theorem linearIndependent_swapColumns (ha : LinearIndependent ℚ A.col) (i j : Fin n) :
    LinearIndependent ℚ (swapColumns A i j).col :=
  ha.comp _ (Equiv.swap i j).injective

private theorem prefix_permutation (adj : j.val = i.val + 1) (hk : k ≤ n)
    (other : k ≠ j.val) :
    ∃ e : Equiv.Perm (Fin k), prefixMatrix (swapColumns A i j) k hk =
      (prefixMatrix A k hk).submatrix id e := by
  by_cases h : k ≤ i.val
  · refine ⟨Equiv.refl _, ?_⟩
    ext r a
    change A r (Equiv.swap i j (Fin.castLE hk a)) = A r (Fin.castLE hk a)
    rw [Equiv.swap_apply_of_ne_of_ne]
    · intro eq
      have : a.val = i.val := congrArg Fin.val eq
      omega
    · intro eq
      have : a.val = j.val := congrArg Fin.val eq
      omega
  · let x : Fin k := ⟨i.val, by omega⟩
    let y : Fin k := ⟨j.val, by omega⟩
    refine ⟨Equiv.swap x y, ?_⟩
    ext r a
    change A r (Equiv.swap i j (Fin.castLE hk a)) = A r (Fin.castLE hk (Equiv.swap x y a))
    by_cases hx : a = x
    · subst a
      rw [Equiv.swap_apply_left, show Fin.castLE hk x = i from rfl, Equiv.swap_apply_left]
      rfl
    by_cases hy : a = y
    · subst a
      rw [Equiv.swap_apply_right, show Fin.castLE hk y = j from rfl, Equiv.swap_apply_right]
      rfl
    rw [Equiv.swap_apply_of_ne_of_ne hx hy, Equiv.swap_apply_of_ne_of_ne]
    · exact fun eq => hx (Fin.ext (congrArg (@Fin.val n) eq))
    · exact fun eq => hy (Fin.ext (congrArg (@Fin.val n) eq))

/-- Every prefix that contains neither exchanged column or both has the same integer span. -/
theorem prefixLattice_swap_of_ne (adj : j.val = i.val + 1) (other : k ≠ j.val) :
    prefixLattice (swapColumns A i j) k = prefixLattice A k := by
  by_cases hk : k ≤ n
  · obtain ⟨e, he⟩ := prefix_permutation A adj hk other
    rw [← columnLattice_prefixMatrix _ hk, ← columnLattice_prefixMatrix A hk, he,
      columnLattice_reindex]
  · rw [prefixLattice_of_le _ (le_of_not_ge hk), prefixLattice_of_le A (le_of_not_ge hk),
      columnLattice_swapColumns]

variable [Fintype ι]

/-- Exactly one prefix length can have a changed Gram determinant. -/
theorem prefixGramDet_swap_of_ne (adj : j.val = i.val + 1) (hk : k ≤ n) (other : k ≠ j.val) :
    prefixGramDet (swapColumns A i j) k hk = prefixGramDet A k hk := by
  obtain ⟨e, he⟩ := prefix_permutation A adj hk other
  unfold prefixGramDet
  rw [he, gram_det_reindex]

/-- The first changed residual equals the old later residual plus its component
along the old earlier direction. -/
theorem rationalGS_swap_left (adj : j.val = i.val + 1) :
    rationalGS (swapColumns A i j) i = rationalGS A j + gsCoeff A i j • rationalGS A i := by
  have cut : Finset.Iio j = insert i (Finset.Iio i) := by
    ext a
    simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff]
    omega
  rw [rationalGS_eq_projectAway, prefixLattice_swap_of_ne A adj (by omega),
    swapColumns_col, Equiv.swap_apply_left, ← gsResidual_eq_projectAway,
    rationalGS_eq_sub_sum A j, cut, Finset.sum_insert (by simp)]
  unfold orthogonalResidual dotComponent gsCoeff gsCoordinate gsLengthSq
  abel

/-- The earlier squared length after the exchange is exactly the right side of
the Lovász comparison on the matrix immediately before the exchange. -/
theorem gsLengthSq_swap_left (adj : j.val = i.val + 1) :
    gsLengthSq (swapColumns A i j) i =
      gsLengthSq A j + gsCoeff A i j ^ 2 * gsLengthSq A i := by
  have hne : i ≠ j := by intro he; subst i; omega
  unfold gsLengthSq
  rw [rationalGS_swap_left A adj]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, rationalGS_orthogonal A hne, rationalGS_orthogonal A hne.symm]
  ring

/-- Cross multiplication avoids dividing by a possibly zero old length. -/
theorem prefixGramDet_swap_mul (adj : j.val = i.val + 1) :
    prefixGramDet (swapColumns A i j) (i.val + 1) i.isLt * gsLengthSq A i =
      prefixGramDet A (i.val + 1) i.isLt *
        (gsLengthSq A j + gsCoeff A i j ^ 2 * gsLengthSq A i) := by
  rw [prefixGramDet_succ _ i.isLt, prefixGramDet_succ A i.isLt,
    prefixGramDet_swap_of_ne A adj _ (by omega)]
  change prefixGramDet A i.val _ * gsLengthSq (swapColumns A i j) i * _ =
    prefixGramDet A i.val _ * gsLengthSq A i * _
  rw [gsLengthSq_swap_left A adj]
  ring

end CVPBase
