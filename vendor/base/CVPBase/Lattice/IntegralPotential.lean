/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Lattice.PrefixDeterminant
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Integral potential for a rational lattice

The denominator of a fixed presentation `A` clears every column of any
family `B` in its lattice. For independent columns of `B`, the resulting
prefix Gram determinants and their product are positive integers.
-/

public section

namespace CVPBase
open scoped Matrix

variable {m d n : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (B : Matrix (Fin m) (Fin n) ℚ)
  (hle : columnLattice B ≤ columnLattice A) (hb : LinearIndependent ℚ B.col)

include hle hb in
/-- Scaling the first `k` columns by `A.den` gives a positive integral Gram determinant,
including the value one for the empty prefix. -/
theorem scaledPrefixGram_nat (k : ℕ) (hk : k ≤ n) :
    ∃ t : ℕ, 0 < t ∧ (A.den : ℚ) ^ (2 * k) * prefixGramDet B k hk = (t : ℚ) := by
  let P := prefixMatrix B k hk
  have hP : columnLattice P ≤ columnLattice A :=
    columnLattice_le_iff.mpr fun j => hle (col_mem_columnLattice B (Fin.castLE hk j))
  obtain ⟨C, hC⟩ := (columnLattice_le_iff_exists_matrix A P).mp hP
  let D := (A.den : ℚ)
  have hD : 0 < D := Nat.cast_pos.mpr (Nat.pos_of_ne_zero A.den_ne_zero)
  let N := A.num
  have hN : N.map (Int.castRingHom ℚ) = D • A :=
    (inv_smul_eq_iff₀ hD.ne').mp A.inv_denom_smul_num
  let M := N * C
  have hM : M.map (Int.castRingHom ℚ) = D • P := by
    rw [hC, ← Matrix.smul_mul, ← hN, ← Matrix.map_mul]
  let z := (Mᵀ * M).det
  have hGram : (Mᵀ * M).map (Int.castRingHom ℚ) = D ^ 2 • (Pᵀ * P) := by
    rw [Matrix.map_mul, Matrix.transpose_map, hM, Matrix.transpose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, pow_two]
  have hz : D ^ (2 * k) * prefixGramDet B k hk = (z : ℚ) := by
    have hdet : ((Mᵀ * M).map (Int.castRingHom ℚ)).det = (z : ℚ) :=
      ((Int.castRingHom ℚ).map_det (Mᵀ * M)).symm
    rw [hGram, Matrix.det_smul, Fintype.card_fin, ← pow_mul] at hdet
    exact hdet
  have hzpos : 0 < z := by
    apply (Int.cast_pos (R := ℚ)).mp
    rw [← hz]
    exact mul_pos (pow_pos hD _) (gram_det_pos_iff.mpr (linearIndependent_prefixMatrix hb hk))
  refine ⟨z.toNat, Int.lt_toNat.mpr hzpos, ?_⟩
  rw [hz, ← Int.cast_natCast, Int.toNat_of_nonneg hzpos.le]

include hle hb in
/-- The product of the scaled Gram determinants of all nonempty prefixes is a positive
natural number, with value one for an empty family. -/
theorem scaledPrefixProduct_nat :
    ∃ t : ℕ, 0 < t ∧
      (∏ i : Fin n, (A.den : ℚ) ^ (2 * (i.val + 1)) *
        prefixGramDet B (i.val + 1) i.isLt) = (t : ℚ) := by
  choose t ht heq using fun i : Fin n => scaledPrefixGram_nat A B hle hb (i.val + 1) i.isLt
  refine ⟨∏ i, t i, Finset.prod_pos fun i _ => ht i, ?_⟩
  rw [Nat.cast_prod]
  exact Finset.prod_congr rfl fun i _ => heq i

end CVPBase
