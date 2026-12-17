/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Cauchy–Binet and bounds by square minors retaining every column

An increasing embedding selects each set of indices once and gives the
same order to the columns of the first matrix and the rows of the second.

Adapted from Yiming Gao and Honggang Hu, `RSA/LinAlg/CauchyBinet.lean`,
Apache-2.0. See `NOTICE.md`.
-/

public section

namespace CVPBase

open Module
open scoped Matrix

variable {R ι : Type*} [CommRing R] [Fintype ι] [LinearOrder ι] {m : ℕ}

/-- Cauchy–Binet over a commutative ring with an arbitrary finite ordered middle index. -/
theorem det_mul_eq_sum_minors (A : Matrix (Fin m) ι R) (B : Matrix ι (Fin m) R) :
    (A * B).det = ∑ s : Fin m ↪o ι, (A.submatrix id s).det * (B.submatrix s id).det := by
  let b := Pi.basisFun R ι
  let row (i : Fin m) : Dual R (ι → R) := b.constr R (A i)
  let pair := exteriorPower.pairingDual R (ι → R) m (exteriorPower.ιMulti R m row)
  let wedge := exteriorPower.ιMulti R m B.col
  let e := b.exteriorPower m
  let rows := (Set.powersetCard.ofFinEmbEquiv (I := ι) (n := m)).symm
  have eval (x : Fin m → ι → R) :
      pair (exteriorPower.ιMulti R m x) = (Matrix.of fun i j => row i (x j)).det := by
    dsimp only [pair]
    rw [exteriorPower.pairingDual_ιMulti_ιMulti, ← Matrix.det_transpose]
    rfl
  have product : pair wedge = (A * B).det := by
    dsimp only [wedge]
    rw [eval]
    congr 1
    ext i j
    simp [row, b, Basis.constr_apply_fintype, Matrix.mul_apply, smul_eq_mul, mul_comm]
  have coord (s : Set.powersetCard ι m) :
      e.repr wedge s = (B.submatrix (rows s) id).det := by
    dsimp only [e, wedge]
    rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti,
      ← Matrix.det_transpose]
    exact congrArg Matrix.det (Matrix.ext fun i j => by simp [b, rows, Basis.coord_apply])
  have dual (s : Set.powersetCard ι m) :
      pair (e s) = (A.submatrix id (rows s)).det := by
    dsimp only [e]
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, eval]
    congr 1
    ext i j
    simp [row, rows]
  rw [← product, ← e.sum_repr wedge, map_sum, ← Equiv.sum_comp rows]
  simp_rw [map_smul, coord, dual, smul_eq_mul, mul_comm]

/-- The Gram determinant is the sum of the squares of the full-column minors. -/
theorem det_gram_eq_sum_sq_minors (A : Matrix ι (Fin m) R) :
    (Aᵀ * A).det = ∑ s : Fin m ↪o ι, (A.submatrix s id).det ^ 2 := by
  rw [det_mul_eq_sum_minors]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Matrix.transpose_submatrix, Matrix.det_transpose, pow_two]

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- Selecting as many distinct rows as columns gives a lower bound, with all columns kept. -/
theorem minor_det_sq_le_gram_det (A : Matrix ι (Fin m) R) (s : Fin m ↪o ι) :
    (A.submatrix s id).det ^ 2 ≤ (Aᵀ * A).det := by
  rw [det_gram_eq_sum_sq_minors]
  exact Finset.single_le_sum (f := fun t : Fin m ↪o ι => (A.submatrix t id).det ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ s)

/-- A uniform bound on the full-column square minors gives a binomial upper bound. -/
theorem gram_det_le_choose_mul_sq (A : Matrix ι (Fin m) R) (M : R)
    (h : ∀ s : Fin m ↪o ι, |(A.submatrix s id).det| ≤ M) :
    (Aᵀ * A).det ≤ ((Fintype.card ι).choose m : R) * M ^ 2 := by
  have card : Fintype.card (Fin m ↪o ι) = (Fintype.card ι).choose m := by
    rw [Fintype.card_congr Set.powersetCard.ofFinEmbEquiv, Fintype.card_eq_nat_card,
      Set.powersetCard.card, Nat.card_eq_fintype_card]
  rw [det_gram_eq_sum_sq_minors]
  calc
    _ ≤ ∑ _s : Fin m ↪o ι, M ^ 2 :=
      Finset.sum_le_sum fun s _ => sq_le_sq.mpr ((h s).trans (le_abs_self M))
    _ = _ := by simp [card, nsmul_eq_mul]

end CVPBase
