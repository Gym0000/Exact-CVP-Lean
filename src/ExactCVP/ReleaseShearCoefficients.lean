import ExactCVP.ReleaseShearMatrix

/-!
# Executable action on signed coefficient vectors

A row of the prefix needs one sum over the suffix. A suffix row is copied.
The implementation works directly on finite indices, and its specification
uses matrix multiplication and the split coordinates from the circular key.
-/

namespace CVPRelease.Shear

open CVP.BinaryFiber CVP.CircleKeys
open scoped Matrix

variable {d m : ℕ}

/-- Read an integer vector in split order. -/
def splitCoeffs {a b : ℕ} (z : Fin (a+b) → ℤ) : Fin a ⊕ Fin b → ℤ
  | .inl i => z (i.castAdd b)
  | .inr k => z (k.natAdd a)

/-- Flatten the prefix and suffix without changing either order. -/
def joinCoeffs {a b : ℕ} (z : Fin a ⊕ Fin b → ℤ) (i : Fin (a+b)) : ℤ := z (splitIndex i)

theorem splitCoeffs_eq (z : Fin (15*d+m) → ℤ) : splitCoeffs z = e d m z := by
  funext i
  cases i <;> rfl

theorem joinCoeffs_eq (z : Fin (15*d) ⊕ Fin m → ℤ) : joinCoeffs z = (e d m).symm z := by
  funext i
  rw [joinCoeffs, splitIndex_eq]
  rfl

private def sumInt : (n : ℕ) → (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | n+1, f => f ⟨0, Nat.zero_lt_succ n⟩ + sumInt n (fun i => f i.succ)

private theorem sumInt_eq (n : ℕ) (f : Fin n → ℤ) : sumInt n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    rw [sumInt, Fin.sum_univ_succ, ih]
    have h : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n+1)) = 0 := by simp
    rw [h]

variable (M : Maps (15*d) m) (j : ℕ)

/-- Apply the matrix without constructing the zero blocks or summing over them. -/
def applyT (z : Fin (15*d+m) → ℤ) (r : Fin (15*d+m)) : ℤ :=
  match splitIndex r with
  | .inl i => Int.pow 2 (visits d j i) * z (i.castAdd m) +
      sumInt m (fun k => Int.ofNat (M i k).val * z (k.natAdd (15*d)))
  | .inr k => z (k.natAdd (15*d))

theorem applyT_eq (z : Fin (15*d+m) → ℤ) : applyT M j z = T M j *ᵥ z := by
  funext r
  cases r using Fin.addCases with
  | left i =>
    simp only [applyT, splitIndex_eq, finSumFinEquiv_symm_apply_castAdd, sumInt_eq, mulVec_left]
    rfl
  | right k => simp [applyT, splitIndex_eq, mulVec_right]

theorem applyT_shear (z : Fin (15*d+m) → ℤ) :
    shear (e d m) M (applyT M j z) = fun i => factor d j i * splitCoeffs z i := by
  rw [applyT_eq, splitCoeffs_eq]
  exact funext (shear_mulVec M j z)

theorem range_applyT :
    Set.range (applyT M j) = (level (e d m) M j : Set (Fin (15*d+m) → ℤ)) := by
  rw [funext (applyT_eq M j), range_mulVec]

end CVPRelease.Shear
