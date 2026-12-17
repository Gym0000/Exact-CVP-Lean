/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Lattice.Prefix
public import CVPBase.LinearAlgebra.OrthogonalFamily

/-!
# Exact rational Gram–Schmidt

The table stores the first `k` orthogonalized columns after `k` steps.
Correctness is proved against projection onto the orthogonal complement
of the original prefix. The projection also specifies the result at a
dependent column, so later independent directions can still be recovered.

Adapted from Yiming Gao, `LinftySVP/Preprocessing/RationalGS.lean`,
Apache-2.0. See `NOTICE.md` for upstream provenance.
-/

@[expose] public section

namespace CVPBase
open scoped Matrix

variable {ι : Type*} [Fintype ι] {n : ℕ} (A : Matrix ι (Fin n) ℚ)

/-- A table of unnormalized orthogonalized columns. Unvisited entries start at zero. -/
def gsTable : ℕ → Fin n → ι → ℚ
  | 0 => 0
  | k + 1 =>
    let t := gsTable k
    if h : k < n then
      let j : Fin n := ⟨k, h⟩
      Function.update t j (orthogonalResidual t (Finset.Iio j) (A.col j))
    else t

/-- Gram–Schmidt by rational arithmetic in the input column order. -/
def rationalGS : Fin n → ι → ℚ := gsTable A n

/-- The squared length of the orthogonalized column. -/
def gsLengthSq (j : Fin n) : ℚ := rationalGS A j ⬝ᵥ rationalGS A j

/-- The coefficient of a vector along one orthogonalized column.
A zero direction has coefficient zero. -/
def gsCoordinate (i : Fin n) (x : ι → ℚ) : ℚ :=
  (rationalGS A i ⬝ᵥ x) / gsLengthSq A i

/-- The coefficient of the input column `j` along the orthogonalized column `i`. -/
def gsCoeff (i j : Fin n) : ℚ :=
  gsCoordinate A i (A.col j)

private noncomputable def projected (j : Fin n) : ι → ℚ :=
  projectAway (rationalSpan (prefixLattice A j.val)) (A.col j)

private theorem span_projected (k : ℕ) :
    prefixSpan ℚ (projected A) k = rationalSpan (prefixLattice A k) := by
  rw [rationalSpan_prefixLattice]
  apply prefixSpan_eq_of_sub_mem
  intro j
  rw [← rationalSpan_prefixLattice]
  rw [← neg_sub]
  exact Submodule.neg_mem _ (sub_projectAway_mem _ _)

private theorem projected_orthogonal {i j : Fin n} (h : i ≠ j) :
    projected A i ⬝ᵥ projected A j = 0 := by
  have earlier {a b : Fin n} (hab : a < b) : projected A a ⬝ᵥ projected A b = 0 := by
    apply mem_rationalOrthogonal_iff.mp
      (projectAway_mem (rationalSpan (prefixLattice A b.val)) (A.col b))
    rw [← span_projected]
    exact mem_prefixSpan ℚ _ hab
  rcases h.lt_or_gt with hlt | hgt
  · exact earlier hlt
  · rw [dotProduct_comm]
    exact earlier hgt

private theorem projected_residual (j : Fin n) (x : ι → ℚ) :
    projectAway (rationalSpan (prefixLattice A j.val)) x =
      orthogonalResidual (projected A) (Finset.Iio j) x := by
  rw [← span_projected, prefixSpan]
  have eq : {i : Fin n | i.val < j.val} = (Finset.Iio j : Set (Fin n)) := by
    ext i
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Iio, Fin.lt_def]
  rw [eq]
  exact projectAway_orthogonal_family _ _ (fun _ _ _ _ h => projected_orthogonal A h) _

/-- A completed table entry is exactly the projection of that input column.
Subsequent steps leave it unchanged. -/
theorem gsTable_eq_projectAway (k : ℕ) (j : Fin n) (hj : j.val < k) :
    gsTable A k j = projectAway (rationalSpan (prefixLattice A j.val)) (A.col j) := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rw [gsTable]
    by_cases hk : k < n
    · simp only [dite_eq_left hk]
      by_cases he : j = ⟨k, hk⟩
      · subst j
        rw [Function.update_self, projected_residual]
        unfold orthogonalResidual
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        exact congrArg (fun v => dotComponent v (A.col ⟨k, hk⟩))
          (ih i (show i < (⟨k, hk⟩ : Fin n) from Finset.mem_Iio.mp hi))
      · rw [Function.update_of_ne he]
        exact ih j (by have : j.val ≠ k := fun h => he (Fin.ext h); omega)
    · simp only [dite_eq_right hk]
      exact ih j (by omega)

/-- The executable result agrees with orthogonal projection, even for dependent prefixes. -/
theorem rationalGS_eq_projectAway (j : Fin n) :
    rationalGS A j = projectAway (rationalSpan (prefixLattice A j.val)) (A.col j) :=
  gsTable_eq_projectAway A n j j.isLt

private theorem rationalGS_eq_projected : rationalGS A = projected A :=
  funext (rationalGS_eq_projectAway A)

/-- Orthogonalization preserves every rational prefix span. -/
theorem prefixSpan_rationalGS (k : ℕ) :
    prefixSpan ℚ (rationalGS A) k = rationalSpan (prefixLattice A k) := by
  rw [rationalGS_eq_projected, span_projected]

/-- Distinct outputs are perpendicular, allowing zero entries. -/
theorem rationalGS_orthogonal {i j : Fin n} (h : i ≠ j) :
    rationalGS A i ⬝ᵥ rationalGS A j = 0 := by
  rw [rationalGS_eq_projected]
  exact projected_orthogonal A h

/-- Subtracting the preceding components projects any rational point away from the prefix. -/
theorem gsResidual_eq_projectAway (j : Fin n) (x : ι → ℚ) :
    orthogonalResidual (rationalGS A) (Finset.Iio j) x =
      projectAway (rationalSpan (prefixLattice A j.val)) x := by
  rw [rationalGS_eq_projected, projected_residual]

/-- The triangular recurrence in the original column order. -/
theorem rationalGS_eq_sub_sum (j : Fin n) :
    rationalGS A j = A.col j - ∑ i ∈ Finset.Iio j, gsCoeff A i j • rationalGS A i := by
  exact (rationalGS_eq_projectAway A j).trans (gsResidual_eq_projectAway A j (A.col j)).symm

/-- Squared lengths are nonnegative rational numbers. -/
theorem gsLengthSq_nonneg (j : Fin n) : 0 ≤ gsLengthSq A j :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- A zero entry detects exactly a column in the rational span of its predecessors. -/
theorem gsLengthSq_eq_zero_iff (j : Fin n) :
    gsLengthSq A j = 0 ↔ A.col j ∈ rationalSpan (prefixLattice A j.val) := by
  rw [gsLengthSq, dotProduct_self_eq_zero, rationalGS_eq_projectAway,
    ← LinearMap.mem_ker, ker_projectAway]

end CVPBase
