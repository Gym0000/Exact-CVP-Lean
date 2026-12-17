import CVP.CircleKeys
import CVP.FlagBasis
import Mathlib

/-!
# The integer matrix for a circular level

The executable matrix uses the ordinary consecutive numbering of the two
blocks. The split equivalence and the additive coordinates identify this
numbering with the one in the circular key.
-/

namespace CVPRelease.Shear

open CVP.BinaryFiber CVP.CircleKeys
open scoped Matrix

-- Keep the index arithmetic in the executable matrix free of axioms.
private theorem suffix_lt {a x b : ℕ} (h : a ≤ x) (hx : x < a + b) : x - a < b := by
  induction a generalizing x with
  | zero =>
    rw [Nat.zero_add] at hx
    exact hx
  | succ a ih =>
    cases x with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ x =>
      rw [Nat.succ_add] at hx
      rw [Nat.succ_sub_succ_eq_sub]
      exact ih (Nat.le_of_succ_le_succ h) (Nat.lt_of_succ_lt_succ hx)

/-- Read a flat index as either a prefix or a suffix index. -/
def splitIndex {a b : ℕ} (i : Fin (a+b)) : Fin a ⊕ Fin b :=
  if h : i.val < a then .inl ⟨i.val, h⟩
  else .inr ⟨i.val - a, suffix_lt (Nat.le_of_not_lt h) i.isLt⟩

variable {d m : ℕ} (M : Maps (15*d) m) (j : ℕ)

/-- Upper triangular integer matrix with the same binary lift at every depth. -/
def T : Matrix (Fin (15*d+m)) (Fin (15*d+m)) ℤ :=
  fun r c =>
    match splitIndex r, splitIndex c with
    | .inl i, .inl l => if l = i then Int.pow 2 (visits d j i) else 0
    | .inl i, .inr k => Int.ofNat (M i k).val
    | .inr _, .inl _ => 0
    | .inr k, .inr l => if l = k then 1 else 0

/-- The order used to read the diagonal and the keys. -/
noncomputable abbrev order (d m : ℕ) : Fin (15*d+m) ≃ Fin (15*d) ⊕ Fin m := finSumFinEquiv.symm

/-- The additive coordinates of an integer coefficient vector, in split order. -/
noncomputable def e (d m : ℕ) : (Fin (15*d+m) → ℤ) ≃+ ((Fin (15*d) ⊕ Fin m) → ℤ) where
  toFun z := z ∘ (order d m).symm
  invFun v := v ∘ order d m
  left_inv z := by funext i; simp
  right_inv v := by funext i; simp
  map_add' _ _ := rfl

@[simp] theorem e_inl (z : Fin (15*d+m) → ℤ) (i : Fin (15*d)) :
    e d m z (.inl i) = z (i.castAdd m) := rfl

@[simp] theorem e_inr (z : Fin (15*d+m) → ℤ) (k : Fin m) :
    e d m z (.inr k) = z (k.natAdd (15*d)) := rfl

theorem splitIndex_eq {a b : ℕ} (i : Fin (a+b)) :
    splitIndex i = finSumFinEquiv.symm i := by
  cases i using Fin.addCases with
  | left i => simp [splitIndex, i.isLt]
  | right k => simp [splitIndex]

@[simp] theorem T_left_left (i l : Fin (15*d)) :
    T M j (i.castAdd m) (l.castAdd m) =
      if l = i then (2 : ℤ)^visits d j i else 0 := by
  simp only [T, splitIndex_eq, finSumFinEquiv_symm_apply_castAdd]
  rfl

@[simp] theorem T_left_right (i : Fin (15*d)) (k : Fin m) :
    T M j (i.castAdd m) (k.natAdd (15*d)) = ((M i k).val : ℤ) := by
  simp only [T, splitIndex_eq, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd]
  rfl

@[simp] theorem T_right_left (k : Fin m) (i : Fin (15*d)) :
    T M j (k.natAdd (15*d)) (i.castAdd m) = 0 := by
  simp [T, splitIndex_eq]

@[simp] theorem T_right_right (k l : Fin m) :
    T M j (k.natAdd (15*d)) (l.natAdd (15*d)) = if l = k then 1 else 0 := by
  simp [T, splitIndex_eq]

theorem T_binary (i : Fin (15*d)) (k : Fin m) :
    T M j (i.castAdd m) (k.natAdd (15*d)) = 0 ∨
      T M j (i.castAdd m) (k.natAdd (15*d)) = 1 := by
  rw [T_left_right]
  have h := ZMod.val_lt (M i k)
  omega

theorem T_upper (r c : Fin (15*d+m)) (h : c < r) : T M j r c = 0 := by
  cases r using Fin.addCases <;> cases c using Fin.addCases
  · rw [T_left_left, ite_eq_right]
    exact fun he => h.ne (congrArg (Fin.castAdd m) he)
  · simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at h
    omega
  · exact T_right_left ..
  · rw [T_right_right, ite_eq_right]
    exact fun he => h.ne (congrArg (Fin.natAdd (15*d)) he)

theorem T_isUpperTriangular : (T M j).IsUpperTriangular :=
  fun {_ _} h => T_upper M j _ _ h

theorem T_diag (r : Fin (15*d+m)) : T M j r r = factor d j (order d m r) := by
  cases r using Fin.addCases <;> simp [factor, order]

theorem factor_pos (i : Fin (15*d) ⊕ Fin m) : 0 < factor d j i := by
  cases i with
  | inl i => exact pow_pos (by decide : (0:ℤ) < 2) _
  | inr _ => exact zero_lt_one

theorem T_diag_ne_zero (r : Fin (15*d+m)) : T M j r r ≠ 0 := by
  rw [T_diag]
  exact (factor_pos j _).ne'

/-- The determinant agrees with the counting index in the circular chain. -/
theorem det_T : (T M j).det = (2 : ℤ)^(blocks j * d) := by
  rw [Matrix.det_of_isUpperTriangular (T_isUpperTriangular M j), Fin.prod_univ_add]
  simp [Finset.prod_pow_eq_pow_sum, sum_visits]

theorem det_T_eq_index : (T M j).det = ((level (e d m) M j).index : ℤ) := by
  rw [det_T, index_level, Nat.cast_pow, Nat.cast_ofNat]

/-- The upper output is the scaled upper input plus the binary lift
applied to the unscaled suffix. -/
theorem mulVec_left (z : Fin (15*d+m) → ℤ) (i : Fin (15*d)) :
    (T M j *ᵥ z) (i.castAdd m) = (2 : ℤ)^visits d j i * z (i.castAdd m) +
      ∑ k : Fin m, ((M i k).val : ℤ) * z (k.natAdd (15*d)) := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
  simp [ite_mul]

theorem mulVec_right (z : Fin (15*d+m) → ℤ) (k : Fin m) :
    (T M j *ᵥ z) (k.natAdd (15*d)) = z (k.natAdd (15*d)) := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
  simp [ite_mul]

/-- In the coordinates tested by the key, multiplication is diagonal. -/
theorem shear_mulVec (z : Fin (15*d+m) → ℤ) (i : Fin (15*d) ⊕ Fin m) :
    shear (e d m) M (T M j *ᵥ z) i = factor d j i * e d m z i := by
  cases i <;> simp [shear, upper, factor, mulVec_left, mulVec_right]

theorem mulVec_injective : Function.Injective (T M j).mulVec := by
  intro x y h
  apply (e d m).injective
  funext i
  apply mul_left_cancel₀ (factor_pos j i).ne'
  rw [← shear_mulVec M, ← shear_mulVec M, h]

/-- The divisibility witnesses are the new coefficients in split order. -/
theorem mem_level_iff (x : Fin (15*d+m) → ℤ) :
    x ∈ level (e d m) M j ↔ ∃ z, T M j *ᵥ z = x := by
  rw [mem_level_shear]
  constructor
  · intro hx
    choose v hv using hx
    refine ⟨(e d m).symm v, (shear (e d m) M).injective ?_⟩
    funext i
    rw [shear_mulVec, AddEquiv.apply_symm_apply, hv]
  · rintro ⟨z, rfl⟩ i
    exact ⟨e d m z i, shear_mulVec M j z i⟩

theorem range_mulVec :
    Set.range (T M j).mulVec = (level (e d m) M j : Set (Fin (15*d+m) → ℤ)) :=
  Set.ext fun x => (mem_level_iff M j x).symm

theorem mem_level_iff_existsUnique (x : Fin (15*d+m) → ℤ) :
    x ∈ level (e d m) M j ↔ ∃! z, T M j *ᵥ z = x := by
  rw [mem_level_iff]
  exact ⟨fun ⟨z, hz⟩ => ⟨z, hz, fun _ hy => mulVec_injective M j (hy.trans hz.symm)⟩,
    ExistsUnique.exists⟩

end CVPRelease.Shear
