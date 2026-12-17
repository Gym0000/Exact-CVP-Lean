/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Lattice.PrefixDeterminant
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Rat.Floor

/-!
# Exact size reduction and prefix invariants

Reduce a vector against the original columns in descending order.
Each correction is an integer multiple of an input column. The output
includes the integer coefficients of the correction. An earlier step
cannot change any coordinate whose bound has already been established.

Adapted from Yiming Gao, `LinftySVP/Preprocessing/SizeReduction.lean`,
Apache-2.0. See `NOTICE.md`. This module establishes arithmetic
correctness and preservation of the integer lattice.
-/

@[expose] public section

namespace CVPBase
open scoped Matrix

variable {ι : Type*} {n : ℕ} {A B : Matrix ι (Fin n) ℚ}

/-- Integer triangular changes preserve every prefix lattice, even at dependent columns. -/
theorem prefixLattice_eq_of_sub_mem (h : ∀ j, B.col j - A.col j ∈ prefixLattice A j.val)
    (k : ℕ) : prefixLattice B k = prefixLattice A k :=
  prefixSpan_eq_of_sub_mem ℤ h k

/-- Integer coefficients supported on the first `k` columns give a point of that prefix. -/
theorem latticeMap_mem_prefixLattice {z : Fin n → ℤ} {k : ℕ}
    (h : ∀ i : Fin n, k ≤ i.val → z i = 0) : latticeMap A z ∈ prefixLattice A k := by
  rw [latticeMap_eq_sum]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i.val < k
  · exact Submodule.smul_mem _ _ (mem_prefixSpan ℤ A.col hi)
  · simp [h i (le_of_not_gt hi)]

variable [Fintype ι]

/-- An integer triangular change preserves each orthogonalized vector. -/
theorem rationalGS_eq_of_sub_mem (h : ∀ j, B.col j - A.col j ∈ prefixLattice A j.val) :
    rationalGS B = rationalGS A := by
  funext j
  rw [rationalGS_eq_projectAway, rationalGS_eq_projectAway, prefixLattice_eq_of_sub_mem h,
    ← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, ker_projectAway]
  exact mem_rationalSpan (h j)

variable (A)

/-- Corrections from earlier columns leave the current coordinate unchanged. -/
theorem gsCoordinate_eq_of_sub_mem (i : Fin n) {x y : ι → ℚ}
    (h : x - y ∈ prefixLattice A i.val) : gsCoordinate A i x = gsCoordinate A i y := by
  have hz := mem_rationalOrthogonal_iff.mp
    (projectAway_mem (rationalSpan (prefixLattice A i.val)) (A.col i)) _ (mem_rationalSpan h)
  rw [← rationalGS_eq_projectAway, dotProduct_comm, dotProduct_sub, sub_eq_zero] at hz
  rw [gsCoordinate, gsCoordinate, hz]

/-- Subtracting a multiple of the original column shifts its nondegenerate coordinate
by precisely that integer. -/
theorem gsCoordinate_sub_zsmul (i : Fin n) (x : ι → ℚ) (a : ℤ) (hi : gsLengthSq A i ≠ 0) :
    gsCoordinate A i (x - a • A.col i) = gsCoordinate A i x - a := by
  have hz := mem_rationalOrthogonal_iff.mp
    (projectAway_mem (rationalSpan (prefixLattice A i.val)) (A.col i)) _
    (sub_projectAway_mem _ (A.col i))
  rw [← rationalGS_eq_projectAway, dotProduct_comm, dotProduct_sub, sub_eq_zero] at hz
  have self : rationalGS A i ⬝ᵥ A.col i = gsLengthSq A i := hz
  rw [gsCoordinate, dotProduct_sub, ← Int.cast_smul_eq_zsmul ℚ, dotProduct_smul,
    smul_eq_mul, self, sub_div, mul_div_cancel_right₀ _ hi]
  rfl

/-- A nearest-integer correction bounds the coordinate in absolute value by one half.
At a zero direction the coordinate is zero by definition. -/
theorem gsCoordinate_round_le (i : Fin n) (x : ι → ℚ) :
    |gsCoordinate A i (x - round (gsCoordinate A i x) • A.col i)| ≤ 1 / 2 := by
  by_cases hi : gsLengthSq A i = 0
  · simp [gsCoordinate, hi]
  · rw [gsCoordinate_sub_zsmul A i _ _ hi]
    exact abs_sub_round _

/-- Descending size reduction against the first `k` columns. The result is the
reduced vector paired with the integer coefficients subtracted from the input. -/
def reduceByPrefix : (k : ℕ) → k ≤ n → (ι → ℚ) → (ι → ℚ) × (Fin n → ℤ)
  | 0, _, x => (x, 0)
  | k + 1, hk, x =>
    let j : Fin n := ⟨k, hk⟩
    let a := round (gsCoordinate A j x)
    let r := reduceByPrefix k (Nat.le_of_lt hk) (x - a • A.col j)
    (r.1, r.2 + Pi.single j a)

/-- The returned coefficients certify the correction, vanish outside the prefix,
and all requested coordinates of the same output meet the size bound. -/
theorem reduceByPrefix_spec (k : ℕ) (hk : k ≤ n) (x : ι → ℚ) :
    let r := reduceByPrefix A k hk x
    x - r.1 = latticeMap A r.2 ∧
      (∀ i : Fin n, k ≤ i.val → r.2 i = 0) ∧
      ∀ i : Fin n, i.val < k → |gsCoordinate A i r.1| ≤ 1 / 2 := by
  induction k generalizing x with
  | zero => simp [reduceByPrefix, -latticeMap_apply]
  | succ k ih =>
    let j : Fin n := ⟨k, hk⟩
    let a := round (gsCoordinate A j x)
    let y := x - a • A.col j
    let r := reduceByPrefix A k (Nat.le_of_lt hk) y
    obtain ⟨hc, hs, hr⟩ := ih (Nat.le_of_lt hk) y
    have earlier : y - r.1 ∈ prefixLattice A k := hc.symm ▸ latticeMap_mem_prefixLattice hs
    rw [reduceByPrefix]
    refine ⟨?_, ?_, ?_⟩
    · change x - r.1 = latticeMap A (r.2 + Pi.single j a)
      rw [map_add, latticeMap_single, ← show y - r.1 = latticeMap A r.2 from hc]
      dsimp only [y]
      abel
    · intro i hi
      have hne : i ≠ j := by intro he; subst i; exact Nat.not_succ_le_self k hi
      change (r.2 + Pi.single j a : Fin n → ℤ) i = 0
      rw [Pi.add_apply, Pi.single_eq_of_ne hne, add_zero]
      exact hs i (by omega)
    · intro i hi
      change |gsCoordinate A i r.1| ≤ 1 / 2
      by_cases he : i.val = k
      · have eq : i = j := Fin.ext he
        rw [eq, ← gsCoordinate_eq_of_sub_mem A j earlier]
        exact gsCoordinate_round_le A j x
      · exact hr i (by omega)

/-- Size reduce every column against its predecessors, using the same input basis throughout. -/
def sizeReduce : Matrix ι (Fin n) ℚ :=
  Matrix.of fun r j => (reduceByPrefix A j.val j.isLt.le (A.col j)).1 r

/-- Every off-diagonal Gram–Schmidt coefficient above the diagonal has magnitude at most 1/2. -/
def IsSizeReduced : Prop :=
  ∀ i j : Fin n, i < j → |gsCoeff A i j| ≤ 1 / 2

/-- Each changed column differs from its input by an integer combination of earlier columns. -/
theorem sizeReduce_sub_mem (j : Fin n) :
    (sizeReduce A).col j - A.col j ∈ prefixLattice A j.val := by
  obtain ⟨hc, hs, _⟩ := reduceByPrefix_spec A j.val j.isLt.le (A.col j)
  rw [← neg_sub]
  apply Submodule.neg_mem
  change A.col j - (reduceByPrefix A j.val j.isLt.le (A.col j)).1 ∈ _
  rw [hc]
  exact latticeMap_mem_prefixLattice hs

/-- Size reduction preserves each prefix as an integer lattice. -/
theorem prefixLattice_sizeReduce (k : ℕ) :
    prefixLattice (sizeReduce A) k = prefixLattice A k :=
  prefixLattice_eq_of_sub_mem (sizeReduce_sub_mem A) k

/-- The full lattice is preserved even if the input has dependent columns. -/
theorem columnLattice_sizeReduce : columnLattice (sizeReduce A) = columnLattice A := by
  simpa only [prefixLattice_of_le _ (le_refl n)] using prefixLattice_sizeReduce A n

/-- The entire orthogonalized family is unchanged by size reduction. -/
theorem rationalGS_sizeReduce : rationalGS (sizeReduce A) = rationalGS A :=
  rationalGS_eq_of_sub_mem (sizeReduce_sub_mem A)

/-- The squared lengths are unchanged, including at zero directions. -/
theorem gsLengthSq_sizeReduce (j : Fin n) : gsLengthSq (sizeReduce A) j = gsLengthSq A j := by
  rw [gsLengthSq, rationalGS_sizeReduce]
  rfl

/-- Every prefix Gram determinant is unchanged by size reduction. -/
theorem prefixGramDet_sizeReduce {k : ℕ} (hk : k ≤ n) :
    prefixGramDet (sizeReduce A) k hk = prefixGramDet A k hk := by
  simp only [prefixGramDet_eq_prod, gsLengthSq_sizeReduce]

/-- Size reduction preserves and reflects independence of the input columns. -/
theorem linearIndependent_sizeReduce_iff :
    LinearIndependent ℚ (sizeReduce A).col ↔ LinearIndependent ℚ A.col := by
  simp only [linearIndependent_iff_gsLengthSq_pos, gsLengthSq_sizeReduce]

/-- All size bounds refer to the coefficients of the returned matrix. -/
theorem isSizeReduced_sizeReduce : IsSizeReduced (sizeReduce A) := by
  intro i j hij
  rw [gsCoeff, gsCoordinate, gsLengthSq, rationalGS_sizeReduce]
  exact (reduceByPrefix_spec A j.val j.isLt.le (A.col j)).2.2 i hij

end CVPBase
