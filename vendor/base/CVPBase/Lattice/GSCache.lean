/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Lattice.GramSchmidtTable

/-!
# Materialized Gram–Schmidt data

One pass stores every vector, its squared length, and the strictly upper
triangle of the coefficient matrix. A zero direction contributes zero.
Indices are zero-based. This is an execution interface for repeated queries
and size reduction. The functional recurrence remains the specification.
The equalities below concern values, without any machine cost claim.
-/

public section

namespace CVPBase
open scoped Matrix

variable {m n : ℕ}

/-- Materialized data for the indicated input. The outer index of both tables
is the input column. Coefficients at and below the diagonal are stored as zero. -/
structure GSCache (A : Matrix (Fin m) (Fin n) ℚ) where
  /-- Orthogonalized columns in input order. -/
  vectors : Vector (Vector ℚ m) n
  /-- One squared length per column. -/
  lengths : Vector ℚ n
  /-- For column j, the coefficients along the previous directions. -/
  coefficients : Vector (Vector ℚ n) n

namespace GSCache

variable {A : Matrix (Fin m) (Fin n) ℚ}

/-- Read a stored vector, without evaluating the functional recurrence. -/
@[expose] def col (c : GSCache A) (j : Fin n) (r : Fin m) := c.vectors[j][r]

/-- Read coefficient i of column j, for i strictly before j. -/
@[expose] def coeff (c : GSCache A) (i j : Fin n) := c.coefficients[j][i]

private theorem ofFn_at {α : Type*} {l : ℕ} (f : Fin l → α) (i : Fin l) :
    (Vector.ofFn f)[i] = f i := by
  rw [Fin.getElem_fin, Vector.getElem_ofFn]

private def weights (c : GSCache A) (j : Fin n) : Vector ℚ n :=
  Vector.ofFn fun i => if i < j then (c.col i ⬝ᵥ A.col j) / c.lengths[i] else 0

private def nextVector (c : GSCache A) (j : Fin n) (w : Vector ℚ n) : Vector ℚ m :=
  Vector.ofFn fun r => A r j - ∑ i ∈ Finset.Iio j, w[i] * c.col i r

private def append (c : GSCache A) (j : Fin n) : GSCache A :=
  let w := c.weights j
  let v := c.nextVector j w
  let u : Fin m → ℚ := fun r => v[r]
  ⟨c.vectors.set j v, c.lengths.set j (u ⬝ᵥ u), c.coefficients.set j w⟩

private def build (A : Matrix (Fin m) (Fin n) ℚ) : ℕ → GSCache A
  | 0 => ⟨Vector.replicate n (Vector.replicate m 0), Vector.replicate n 0,
      Vector.replicate n (Vector.replicate n 0)⟩
  | k + 1 =>
    let c := build A k
    if h : k < n then c.append ⟨k, h⟩ else c

private def CorrectAt (c : GSCache A) (j : Fin n) : Prop :=
  c.col j = rationalGS A j ∧ c.lengths[j] = gsLengthSq A j ∧
    ∀ i : Fin n, c.coeff i j = if i < j then gsCoeff A i j else 0

private theorem append_correct (c : GSCache A) (j : Fin n)
    (prev : ∀ i < j, c.CorrectAt i) : (c.append j).CorrectAt j := by
  have hw (i : Fin n) : (c.weights j)[i] = if i < j then gsCoeff A i j else 0 := by
    rw [weights, ofFn_at]
    split
    · rename_i hi
      rw [(prev i hi).1, (prev i hi).2.1]
      rfl
    · rfl
  have hv : (fun r : Fin m => (c.nextVector j (c.weights j))[r]) = rationalGS A j := by
    rw [rationalGS_eq_sub_sum]
    funext r
    simp only [nextVector, ofFn_at, Pi.sub_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
    apply congrArg (A r j - ·)
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij := Finset.mem_Iio.mp hi
    rw [hw, ite_eq_left hij, (prev i hij).1]
  unfold CorrectAt col coeff append
  simp only [Fin.getElem_fin, Vector.getElem_set_self]
  simp only [Fin.getElem_fin] at hv hw
  rw [hv]
  exact ⟨rfl, rfl, hw⟩

private theorem build_correct (A : Matrix (Fin m) (Fin n) ℚ) (k : ℕ) (j : Fin n)
    (hj : j.val < k) : (build A k).CorrectAt j := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rw [build]
    split
    · rename_i hk
      by_cases h : j.val = k
      · rw [show j = (⟨k, hk⟩ : Fin n) from Fin.ext h]
        exact append_correct _ _ fun i hi => ih i hi
      · unfold CorrectAt col coeff append
        simp only [Fin.getElem_fin,
          Vector.getElem_set_ne hk j.isLt (Ne.symm h)]
        exact ih j (by omega)
    · exact ih j (by omega)

end GSCache

/-- Build the exact cache once and reuse it for all subsequent queries. -/
def gsCache (A : Matrix (Fin m) (Fin n) ℚ) : GSCache A := GSCache.build A n

variable (A : Matrix (Fin m) (Fin n) ℚ)

/-- The stored vector is the specified rational orthogonalized column. -/
theorem gsCache_col (j : Fin n) : (gsCache A).col j = rationalGS A j :=
  (GSCache.build_correct A n j j.isLt).1

/-- Squared lengths are evaluated once when their columns are completed. -/
theorem gsCache_length (j : Fin n) : (gsCache A).lengths[j] = gsLengthSq A j :=
  (GSCache.build_correct A n j j.isLt).2.1

/-- The strict upper triangle stores the actual coefficients. -/
theorem gsCache_coeff (i j : Fin n) :
    (gsCache A).coeff i j = if i < j then gsCoeff A i j else 0 :=
  (GSCache.build_correct A n j j.isLt).2.2 i

/-- The cache and the original materialized vector table agree at every entry. -/
theorem gsCache_entry (j : Fin n) (r : Fin m) :
    (gsCache A).vectors[j][r] = (gsData A n)[j][r] :=
  (congrFun (gsCache_col A j) r).trans (gsData_eq_rationalGS A j r).symm

end CVPBase
