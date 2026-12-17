import ExactCVP.ReleaseGramIntegerMinors

/-!
# One more orthogonal direction

The new residual subtracts exactly one component, with the coefficient
computed against the original vector. A scaled pivot therefore supplies
both the next determinant and the numerator of every such coefficient.
-/

namespace CVPRelease.GramInteger

open GramCore CVPBase RationalChart ProjectionBits
open scoped Matrix

variable {m n k : ℕ}

/-- The orthogonal expansion also applies to the cut after the last column. -/
theorem projectOff_sum (C : Spec.Basis m n) (k : ℕ) (x : Fin m → ℚ) :
    projectOff C k x = x - ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k),
      gsCoordinate C j x • rationalGS C j := by
  let s := Finset.univ.filter (fun j : Fin n => j.val < k)
  have hs : {j : Fin n | j.val < k} = (s : Set (Fin n)) := by
    ext j
    simp [s]
  rw [projectOff_eq, ← prefixSpan_rationalGS, prefixSpan, hs,
    projectAway_orthogonal_family _ s (fun _ _ _ _ h => rationalGS_orthogonal C h)]
  rfl

/-- The scalar multiplier uses `x` itself, including any off-span component. -/
theorem projectOff_succ (C : Spec.Basis m n) (i : Fin n) (x : Fin m → ℚ) :
    projectOff C (i.val + 1) x =
      projectOff C i.val x - gsCoordinate C i x • rationalGS C i := by
  have hs : Finset.univ.filter (fun j : Fin n => j.val < i.val + 1) =
      insert i (Finset.Iio i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_Iio, Fin.lt_def, Fin.ext_iff]
    omega
  rw [projectOff_sum, hs, Finset.sum_insert (by simp), projectOff_eq,
    ← gsResidual_eq_projectAway, orthogonalResidual, add_comm, ← sub_sub]
  rfl

variable {A : Data m n} {x y v : Column m} {i : Fin n} {hk : k ≤ n}

/-- The stored column represents the residual of `x` at the common prefix scale. -/
def Scaled (A : Data m n) (hk : k ≤ n) (x y : Column m) : Prop :=
  GramCore.cast y = prefixGramDet (basis A) k hk • projectOff (basis A) k (GramCore.cast x)

theorem Scaled.zero (A : Data m n) (x : Column m) : Scaled A (Nat.zero_le n) x x := by
  rw [Scaled, prefixGramDet_zero, projectOff_zero, one_smul]

theorem Scaled.unique {z : Column m} (hy : Scaled A hk x y) (hz : Scaled A hk x z) : y = z :=
  cast_injective (Eq.trans hy (Eq.symm hz))

theorem Scaled.apply (hy : Scaled A hk x y) (r : Fin m) :
    (y r : ℚ) = prefixGramDet (basis A) k hk * projectOff (basis A) k (GramCore.cast x) r := by
  rw [cast_apply, show GramCore.cast y = _ from hy, Pi.smul_apply, smul_eq_mul]

theorem Scaled.minor (hy : Scaled A hk x y) (hA : LinearIndependent ℚ (basis A).col)
    (r : Fin m) : y r = (border A hk (Pi.single r 1) x).det :=
  Int.cast_injective (α := ℚ) ((hy.apply r).trans (border_unit hA hk x r).symm)

/-- A dot product with an original column is itself a single bordered minor. -/
theorem Scaled.dot_minor (hy : Scaled A hk x y) (hA : LinearIndependent ℚ (basis A).col)
    (u : Column m) : dot y u = (border A hk u x).det := by
  apply Int.cast_injective (α := ℚ)
  rw [cast_dot, show GramCore.cast y = _ from hy, smul_dotProduct, smul_eq_mul,
    dotProduct_comm, border_det_eq hA]

theorem Scaled.pivot (hv : Scaled A i.isLt.le (A i) v) :
    GramCore.cast v = prefixGramDet (basis A) i.val i.isLt.le • rationalGS (basis A) i := by
  rw [rationalGS_eq_projectOff, basis_col]
  exact hv

/-- The diagonal pairing with the original column gives the next Gram
determinant. The prefix product identity reindexes the one-column extension. -/
theorem Scaled.diagonal (hv : Scaled A i.isLt.le (A i) v) :
    (dot v (A i) : ℚ) = prefixGramDet (basis A) (i.val + 1) i.isLt := by
  rw [cast_dot, hv.pivot, smul_dotProduct, smul_eq_mul, prefixGramDet_succ (basis A) i.isLt,
    gsLengthSq, rationalGS_eq_projectOff, basis_col, projectOff_pairing, dotProduct_comm]

theorem Scaled.diagonal_int (hv : Scaled A i.isLt.le (A i) v) :
    dot v (A i) = ((prefixCols A i.isLt)ᵀ * prefixCols A i.isLt).det :=
  Int.cast_injective (α := ℚ) (hv.diagonal.trans (cast_prefix_det A i.isLt).symm)

theorem Scaled.diagonal_pos (hv : Scaled A i.isLt.le (A i) v)
    (hA : LinearIndependent ℚ (basis A).col) : 0 < dot v (A i) :=
  hv.diagonal_int.symm ▸ prefix_det_pos hA i.isLt

theorem length_ratio (hA : LinearIndependent ℚ (basis A).col) (i : Fin n) :
    gsLengthSq (basis A) i =
      prefixGramDet (basis A) (i.val + 1) i.isLt / prefixGramDet (basis A) i.val i.isLt.le :=
  gsLengthSq_eq_gram_ratio _ i (linearIndependent_prefixMatrix hA i.isLt.le)

/-- Every coefficient numerator has the new determinant as its common denominator. -/
theorem Scaled.dot_eq_mul_coordinate (hv : Scaled A i.isLt.le (A i) v)
    (hA : LinearIndependent ℚ (basis A).col) (x : Column m) :
    (dot v x : ℚ) = (dot v (A i) : ℚ) * gsCoordinate (basis A) i (GramCore.cast x) := by
  have hlen := (linearIndependent_iff_gsLengthSq_pos (basis A)).mp hA i
  rw [hv.diagonal, prefixGramDet_succ (basis A) i.isLt, cast_dot, hv.pivot,
    smul_dotProduct, smul_eq_mul, gsCoordinate]
  change _ = _ * gsLengthSq (basis A) i * (_ / gsLengthSq (basis A) i)
  rw [mul_assoc, mul_div_cancel₀ _ hlen.ne']

theorem Scaled.coordinate (hv : Scaled A i.isLt.le (A i) v)
    (hA : LinearIndependent ℚ (basis A).col) (x : Column m) :
    (dot v x : ℚ) / (dot v (A i) : ℚ) = gsCoordinate (basis A) i (GramCore.cast x) := by
  have he : (dot v (A i) : ℚ) ≠ 0 := by exact_mod_cast (hv.diagonal_pos hA).ne'
  rw [div_eq_iff he, hv.dot_eq_mul_coordinate hA, mul_comm]

theorem Scaled.coeff (hv : Scaled A i.isLt.le (A i) v)
    (hA : LinearIndependent ℚ (basis A).col) (j : Fin n) :
    (dot v (A j) : ℚ) / (dot v (A i) : ℚ) = gsCoeff (basis A) i j :=
  hv.coordinate hA (A j)

end CVPRelease.GramInteger
