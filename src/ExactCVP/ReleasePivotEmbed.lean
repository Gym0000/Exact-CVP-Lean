import ExactCVP.ReleasePivotGeometry

/-!
# Placing the suffix pivot at the actual column of a longer matrix
-/

namespace CVPRelease.Pivot

open CVP.FlagBasis GS Pick ChartBasis

variable {n j : ℕ}

/-- Extend a suffix transformation to all columns by fixing the initial
coordinates. A cut at or past the end fixes every column. -/
def embed (n j : ℕ) (A : Matrix (Fin (n-j)) (Fin (n-j)) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i k => concat n (fun r : Fin j => if i.val = r.val then 1 else 0)
    (fun t => concat n (fun _ : Fin j => 0) (fun s => A s t) i) k

/-- The integer change for the whole basis at column `j`. -/
def atColumn (n j : ℕ) (z : Fin (n-j) → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  embed n j (pivot z)

variable (A : Matrix (Fin (n-j)) (Fin (n-j)) ℤ)

theorem embed_prefix (i k : Fin n) (hk : k.val < j) :
    embed n j A i k = (1 : Matrix (Fin n) (Fin n) ℤ) i k := by
  rw [embed, concat_of_lt _ _ _ hk]
  simp [Matrix.one_apply, Fin.ext_iff]

theorem embed_suffix (i : Fin n) (k : Fin (n-j)) :
    embed n j A i (offset j k) = concat n (fun _ : Fin j => 0) (A.col k) i := by
  unfold embed
  rw [concat_of_le _ _ _ (Nat.le_add_right j k.val)]
  have eq : (⟨(offset j k).val - j, Nat.sub_lt_sub_right (Nat.le_add_right j k.val)
      (offset j k).isLt⟩ : Fin (n-j)) = k := Fin.ext (Nat.add_sub_cancel_left j k.val)
  rw [eq]
  rfl

theorem embed_offset (i k : Fin (n-j)) :
    embed n j A (offset j i) (offset j k) = A i k := by
  rw [embed_suffix, concat_of_le _ _ _ (Nat.le_add_right j i.val)]
  exact congrArg (A.col k) (Fin.ext (Nat.add_sub_cancel_left j i.val))

theorem embed_one : embed n j 1 = 1 := by
  ext i k
  rcases lt_or_ge k.val j with hk | hk
  · exact embed_prefix _ i k hk
  let b : Fin (n-j) := ⟨k.val-j,by omega⟩
  have ek : k = offset j b := Fin.ext (Nat.add_sub_of_le hk).symm
  rw [ek]
  rcases lt_or_ge i.val j with hi | hi
  · rw [embed_suffix, concat_of_lt _ _ _ hi, Matrix.one_apply_ne]
    intro e
    have : i.val = j + b.val := congrArg Fin.val e
    omega
  · let a : Fin (n-j) := ⟨i.val-j,by omega⟩
    have ei : i = offset j a := Fin.ext (Nat.add_sub_of_le hi).symm
    rw [ei, embed_offset]
    simp [Matrix.one_apply, Fin.ext_iff, offset]

theorem det_embed : (embed n j A).det = A.det := by
  by_cases hj : j ≤ n
  · let e : Fin j ⊕ Fin (n-j) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hj))
    have left (i : Fin j) : e (Sum.inl i) = Fin.castLE hj i := rfl
    have right (i : Fin (n-j)) : e (Sum.inr i) = offset j i := rfl
    have blocks : (embed n j A).submatrix e e =
        Matrix.fromBlocks (1 : Matrix (Fin j) (Fin j) ℤ) 0 0 A := by
      ext i k
      cases i <;> cases k <;>
        simp only [Matrix.submatrix_apply, left, right, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
      · rename_i i k
        rw [embed_prefix A _ _ k.isLt]
        simp [Matrix.one_apply,Fin.ext_iff]
      · rename_i i k
        rw [embed_suffix, concat_castLE]
      · rename_i i k
        rw [embed_prefix A _ _ k.isLt, Matrix.one_apply_ne]
        intro h
        have : j + i.val = k.val := congrArg Fin.val h
        omega
      · exact embed_offset A _ _
    rw [← Matrix.det_submatrix_equiv_self e, blocks, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, one_mul]
  · have eq : A = 1 := by
      ext i
      have := i.isLt
      omega
    rw [eq, embed_one, Matrix.det_one, Matrix.det_one]

theorem atColumn_unit (z : Fin (n-j) → ℤ) : IsUnit (atColumn n j z).det := by
  rw [atColumn, det_embed]
  exact pivot_unit z

@[simp] theorem atColumn_zero : atColumn n j 0 = 1 := by
  rw [atColumn, pivot_zero, embed_one]

theorem atColumn_first (z : Fin (n-j) → ℤ) (hj : j < n) :
    Finset.univ.gcd z • (atColumn n j z).col ⟨j,hj⟩ = concat n (0 : Fin j → ℤ) z := by
  let k : Fin (n-j) := ⟨0,Nat.sub_pos_of_lt hj⟩
  have eq : (⟨j,hj⟩ : Fin n) = offset j k := rfl
  funext i
  rw [eq, Pi.smul_apply, Matrix.col_apply, atColumn, embed_suffix]
  rcases lt_or_ge i.val j with hi | hi
  · rw [concat_of_lt _ _ _ hi, concat_of_lt _ _ _ hi, smul_zero]
    rfl
  · rw [concat_of_le _ _ _ hi, concat_of_le _ _ _ hi]
    exact congrFun (gcd_smul_pivot_col z (Nat.sub_pos_of_lt hj)) _

#print axioms embed
#print axioms atColumn
#print axioms det_embed
#print axioms atColumn_unit
#print axioms atColumn_first

end CVPRelease.Pivot
