import ExactCVP.ReleasePivotMatrix

/-!
# Actual suffix coordinates for the reversed block

The linear map on the active interval reverses the coefficients, extends
by zero, and applies the original map. Thus the old and new GS orders
both become the ordinary increasing order on the actual suffix.
-/

noncomputable section

namespace CVPRelease.Pivot

open CVP.FlagBasis GS

variable {n a b : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Reverse the active coordinates and pad with zeros in the actual domain. -/
def includeBlock (n a : ℕ) : (Fin a → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun x i := if h : i.val < a then x (oldOrder ⟨i.val,h⟩) else 0
  map_add' x y := by
    funext i
    simp only [Pi.add_apply]
    split <;> simp
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply]
    split <;> simp

theorem includeBlock_apply (x : Fin a → ℝ) (i : Fin n) :
    includeBlock n a x i = if h : i.val < a then x (oldOrder ⟨i.val,h⟩) else 0 := rfl

theorem includeBlock_input (z : Fin n → ℤ) :
    includeBlock n (active z) (fun k => (input z k : ℝ)) = fun k => (z k : ℝ) := by
  funext i
  rw [includeBlock_apply]
  split
  · rw [input_oldOrder]
    rfl
  · rw [zero_of_active_le z i (by omega), Int.cast_zero]

/-- The real map passed to the block lemma, before any orthogonal projection. -/
def blockMap (a : ℕ) (f : (Fin n → ℝ) →ₗ[ℝ] E) : (Fin a → ℝ) →ₗ[ℝ] E :=
  f.comp (includeBlock n a)

theorem blockMap_input (f : (Fin n → ℝ) →ₗ[ℝ] E) (z : Fin n → ℤ) :
    blockMap (active z) f (fun k => (input z k : ℝ)) = f (fun k => (z k : ℝ)) := by
  rw [blockMap, LinearMap.comp_apply, includeBlock_input]

theorem oldCols_blockMap (f : (Fin n → ℝ) →ₗ[ℝ] E) (ha : a ≤ n) (j : Fin a) :
    oldCols (blockMap a f) j = column f (Fin.castLE ha j) := by
  rw [oldCols_apply, blockMap, LinearMap.comp_apply, column]
  apply congrArg f
  funext i
  rw [includeBlock_apply]
  split
  · simp [Pi.single_apply, oldOrder.injective.eq_iff, Fin.ext_iff]
  · have ne : i ≠ Fin.castLE ha j := by
      intro eq
      have h := congrArg Fin.val eq
      rw [Fin.val_castLE] at h
      omega
    simp [ne]

theorem newCols_blockMap (f : (Fin n → ℝ) →ₗ[ℝ] E) (ha : a ≤ n)
    (D : Matrix (Fin a) (Fin a) ℤ) (j : Fin a) :
    newCols (blockMap a f) D j =
      column (transform f (restore n D)) (Fin.castLE ha j) := by
  rw [newCols_apply, blockMap, LinearMap.comp_apply, ← evalInt_col]
  change f _ = f (fun i => (restore n D i (Fin.castLE ha j) : ℝ))
  apply congrArg f
  funext i
  rw [includeBlock_apply]
  split
  · rename_i hi
    rw [Matrix.col_apply]
    exact congrArg Int.cast (restore_apply D ha ⟨i.val,hi⟩ j).symm
  · rename_i hi
    have ne : i ≠ Fin.castLE ha j := fun h => hi (h ▸ j.isLt)
    rw [restore_row_tail D _ _ (le_of_not_gt hi), Matrix.one_apply_ne ne, Int.cast_zero]

theorem column_tail (f : (Fin n → ℝ) →ₗ[ℝ] E) (D : Matrix (Fin a) (Fin a) ℤ)
    (j : Fin n) (hj : a ≤ j.val) :
    column (transform f (restore n D)) j = column f j := by
  have h : (restore n D).col j = (1 : Matrix (Fin n) (Fin n) ℤ).col j :=
    funext fun i => restore_col_tail D i j hj
  rw [← evalInt_col, h, evalInt_col, transform_one]

/-- Original columns split at the active length, without changing their order. -/
theorem column_append (f : (Fin (a+b) → ℝ) →ₗ[ℝ] E) :
    column f = Fin.append (oldCols (blockMap a f)) (column f ∘ Fin.natAdd a : Fin b → E) := by
  funext j
  cases j using Fin.addCases with
  | left j =>
    rw [Fin.append_left, oldCols_blockMap f (Nat.le_add_right _ _)]
    rfl
  | right j => rw [Fin.append_right]; rfl

/-- Active columns come from the very same matrix used by the block proof. -/
theorem transform_append (f : (Fin (a+b) → ℝ) →ₗ[ℝ] E) (D : Matrix (Fin a) (Fin a) ℤ) :
    column (transform f (restore (a+b) D)) =
      Fin.append (newCols (blockMap a f) D) (column f ∘ Fin.natAdd a : Fin b → E) := by
  funext j
  cases j using Fin.addCases with
  | left j =>
    rw [Fin.append_left, newCols_blockMap f (Nat.le_add_right _ _)]
    rfl
  | right j =>
    rw [Fin.append_right, column_tail f D _ (Nat.le_add_right _ _)]
    rfl

#print axioms includeBlock_input
#print axioms blockMap_input
#print axioms column_append
#print axioms transform_append

end CVPRelease.Pivot
