import ExactCVP.ReleasePivotCore

/-!
# Unimodularity and primitive lift in suffix order
-/

namespace CVPRelease.Pivot

open LinftySVP.Layered.Main GS

variable {n a b : ℕ} (D : Matrix (Fin a) (Fin a) ℤ)

theorem reorder_apply (i j : Fin a) :
    reorder D i j = D (oldOrder i) (newOrder j) := rfl

theorem restore_apply (ha : a ≤ n) (i j : Fin a) :
    restore n D (Fin.castLE ha i) (Fin.castLE ha j) = D (oldOrder i) (newOrder j) := by
  unfold restore extend
  rw [Fin.val_castLE, Fin.val_castLE, dite_eq_left i.isLt, dite_eq_left j.isLt]
  rfl

theorem restore_row_tail (i j : Fin n) (hi : a ≤ i.val) :
    restore n D i j = (1 : Matrix (Fin n) (Fin n) ℤ) i j := by
  rw [restore, extend, dite_eq_right (Nat.not_lt.mpr hi), Matrix.one_apply]

theorem restore_col_tail (i j : Fin n) (hj : a ≤ j.val) :
    restore n D i j = (1 : Matrix (Fin n) (Fin n) ℤ) i j := by
  by_cases hi : i.val < a
  · have ne : i ≠ j := fun e => (Nat.not_lt.mpr hj) (e ▸ hi)
    rw [restore, extend, dite_eq_left hi, dite_eq_right (Nat.not_lt.mpr hj),
      Matrix.one_apply_ne ne]
  · exact restore_row_tail D i j (le_of_not_gt hi)

/-- The block form uses a single common reindexing for both axes. -/
theorem restore_blocks :
    (restore (a + b) D).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (reorder D) 0 0 (1 : Matrix (Fin b) (Fin b) ℤ) := by
  ext i j
  cases i <;> cases j <;>
    simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
  · rename_i i j
    exact restore_apply D (Nat.le_add_right _ _) i j
  · rename_i i j
    rw [restore_col_tail D _ _ (Nat.le_add_right _ _), Matrix.one_apply_ne]
    exact fun h => by have := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega
  · rename_i i j
    rw [restore_row_tail D _ _ (Nat.le_add_right _ _), Matrix.one_apply_ne]
    exact fun h => by have := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega
  · rename_i i j
    rw [restore_row_tail D _ _ (Nat.le_add_right _ _)]
    simp [Matrix.one_apply, Fin.ext_iff]

theorem det_restore (ha : a ≤ n) : (restore n D).det = (reorder D).det := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [← Matrix.det_submatrix_equiv_self (finSumFinEquiv (m := a) (n := b)),
    restore_blocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

theorem abs_det_restore (ha : a ≤ n) : |(restore n D).det| = |D.det| := by
  rw [det_restore D ha]
  exact Matrix.abs_det_submatrix_equiv_equiv oldOrder newOrder D

variable (z : Fin n → ℤ)

theorem pivot_apply (i j : Fin (active z)) :
    pivot z (Fin.castLE (active_le z) i) (Fin.castLE (active_le z) j) =
      C5.completion (input z) (oldOrder i) (newOrder j) := by
  rw [pivot_eq, restore_apply]

theorem pivot_row_tail (i j : Fin n) (hi : active z ≤ i.val) :
    pivot z i j = (1 : Matrix (Fin n) (Fin n) ℤ) i j := by
  rw [pivot_eq, restore_row_tail _ _ _ hi]

theorem pivot_col_tail (i j : Fin n) (hj : active z ≤ j.val) :
    pivot z i j = (1 : Matrix (Fin n) (Fin n) ℤ) i j := by
  rw [pivot_eq, restore_col_tail _ _ _ hj]

@[simp] theorem pivot_zero : pivot (0 : Fin n → ℤ) = 1 := by
  ext i j
  apply pivot_row_tail
  rw [(active_eq_zero_iff _).mpr rfl]
  exact Nat.zero_le _

theorem pivot_unit : IsUnit (pivot z).det := by
  rw [Int.isUnit_iff_abs_eq, pivot_eq, abs_det_restore _ (active_le z),
    ← Int.isUnit_iff_abs_eq]
  exact Completion.completion_unit _

/-- Exact reconstruction, with the positive normalized gcd of the original vector. -/
theorem gcd_smul_pivot_col (hn : 0 < n) :
    Finset.univ.gcd z • (pivot z).col ⟨0,hn⟩ = z := by
  by_cases hz : z = 0
  · subst z
    rw [show Finset.univ.gcd (0 : Fin n → ℤ) = 0 from
      Finset.gcd_eq_zero_iff.mpr fun _ _ => rfl, zero_smul]
  have ha := active_pos hz
  let _ : NeZero (active z) := ⟨ha.ne'⟩
  funext i
  rw [Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
  by_cases hi : i.val < active z
  · let k : Fin (active z) := ⟨i.val,hi⟩
    have h := congrFun (Completion.gcd_smul_completion_col (input z) ha) (oldOrder k)
    rw [Pi.smul_apply, smul_eq_mul, Matrix.col_apply, gcd_input, input_oldOrder] at h
    have eq := pivot_apply z k 0
    rw [newOrder_zero] at eq
    change Finset.univ.gcd z * pivot z (Fin.castLE (active_le z) k)
      (Fin.castLE (active_le z) 0) = _
    rw [eq]
    exact h
  · have ht := le_of_not_gt hi
    have ne : i ≠ (⟨0,hn⟩ : Fin n) := by
      intro e
      have : i.val = 0 := congrArg Fin.val e
      omega
    rw [pivot_row_tail _ _ _ ht, Matrix.one_apply_ne ne, mul_zero, zero_of_active_le z i ht]

theorem pivot_first (hz : z ≠ 0) :
    (pivot z).col ⟨0,dim_pos hz⟩ = Completion.primitiveCoeffs z := by
  funext i
  rw [Completion.primitiveCoeffs_apply]
  apply Int.eq_ediv_of_mul_eq_left (gcd_pos hz).ne'
  rw [mul_comm]
  exact congrFun (gcd_smul_pivot_col z (dim_pos hz)) i

theorem pivot_spec (hz : z ≠ 0) :
    IsUnit (pivot z).det ∧ 0 < Finset.univ.gcd z ∧
    Finset.univ.gcd z • (pivot z).col ⟨0,dim_pos hz⟩ = z ∧
    Finset.univ.gcd ((pivot z).col ⟨0,dim_pos hz⟩) = 1 :=
  ⟨pivot_unit z, gcd_pos hz, gcd_smul_pivot_col z _,
    by rw [pivot_first z hz, Completion.primitiveCoeffs_gcd z hz]⟩

#print axioms restore_blocks
#print axioms abs_det_restore
#print axioms pivot_zero
#print axioms pivot_unit
#print axioms gcd_smul_pivot_col
#print axioms pivot_first
#print axioms pivot_spec

end CVPRelease.Pivot
