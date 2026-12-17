import CVP.CircleKeys
import CVP.CircleTree
import CVP.PairStream
import Mathlib

/-!
# Keys computed from a row of signed basis coefficients

Only the coordinate permutation is inverted. The lattice and its additive
equivalences occur in the specification, never in the executable definitions.
-/

namespace CVPRelease.RouteKey

open CVP CVP.BinaryFiber CVP.IntegerAveraging

variable {d m n : ℕ}

section Vector

variable (M : Maps (15*d) m) (order : Fin n ≃ Fin (15*d) ⊕ Fin m)

/-- One entry of the integral lift of the binary matrix times a suffix coordinate. -/
def term (x : Vec n) (i : Fin (15*d)) (k : Fin m) : ℤ :=
  (M i k).val * x (order.invFun (.inr k))

/-- The row of the matrix product in increasing suffix order. -/
def terms (x : Vec n) (i : Fin (15*d)) : List ℤ :=
  List.ofFn (term M order x i)

/-- Apply the integral shear by subtracting the row sum in the first block. -/
def sheared (x : Vec n) : Fin (15*d) ⊕ Fin m → ℤ
  | .inl i => x (order.invFun (.inl i)) - (terms M order x i).foldl (· + ·) 0
  | .inr k => x (order.invFun (.inr k))

/-- Twice the circular multiplier, including the untouched suffix. -/
def modulus (d j : ℕ) : Fin (15*d) ⊕ Fin m → ℤ
  | .inl i => 2 * Int.pow 2 (CircleKeys.visits d j i)
  | .inr _ => 2

/-- Use unsheared parity at the root and Euclidean remainders at every other level. -/
def vectorKey (j : ℕ) (x : Vec n) : Vec n :=
  if j = 0 then digits 2 x
  else fun i => sheared M order x (order.toFun i) % modulus d j (order.toFun i)

end Vector

/-- The positive-level divisor is the one used by the circular chain. -/
theorem modulus_eq (j : ℕ) (t : Fin (15*d) ⊕ Fin m) :
    modulus d j t = 2 * CircleKeys.factor d j t := by
  cases t with
  | inl i => rfl
  | inr k => exact (mul_one (2 : ℤ)).symm

section Correctness

variable {L : Type*} [AddCommGroup L]
    (e : L ≃+ ((Fin (15*d) ⊕ Fin m) → ℤ)) (M : Maps (15*d) m)
    (b : L ≃+ Vec n) (order : Fin n ≃ Fin (15*d) ⊕ Fin m)
    (compat : ∀ z i, e z (order i) = b z i)

include compat

/-- Agreement holds for every integer vector, even off the child lattice. -/
theorem sheared_eq (x : Vec n) :
    sheared M order x = CircleKeys.shear e M (b.symm x) := by
  have readCoord (t : Fin (15*d) ⊕ Fin m) :
      x (order.invFun t) = e (b.symm x) t := by
    change x (order.symm t) = _
    simpa only [Equiv.apply_symm_apply, AddEquiv.apply_symm_apply] using
      (compat (b.symm x) (order.symm t)).symm
  funext t
  cases t with
  | inr k => exact readCoord (.inr k)
  | inl i =>
    change x (order.invFun (.inl i)) - (terms M order x i).foldl (· + ·) 0 =
      e (b.symm x) (.inl i) - ∑ k : Fin m, (M i k).val * e (b.symm x) (.inr k)
    rw [← List.sum_eq_foldl, terms, Fin.sum_ofFn]
    simp only [term, readCoord]

/-- The implementation agrees with the actual rule, including its distinct root branch. -/
theorem vectorKey_eq_rules (j : ℕ) (x : Vec n) :
    vectorKey M order j x = (CircleTree.rules e M b order).key j x := by
  unfold vectorKey CircleTree.rules IntegerTree.rules
  dsimp only
  split
  · rfl
  · funext i
    rw [sheared_eq e M b order compat, modulus_eq]
    rfl

end Correctness

section Range

variable (M : Maps (15*d) m) (order : Fin n ≃ Fin (15*d) ⊕ Fin m)

/-- Maximum number of magnitude bits of a residue at layer index j. -/
def residueBits (j : ℕ) : ℕ := 1 + (j+2)/3

theorem residueBits_mono {j J : ℕ} (hj : j ≤ J) : residueBits j ≤ residueBits J := by
  unfold residueBits
  omega

theorem modulus_bounds (j : ℕ) (t : Fin (15*d) ⊕ Fin m) :
    0 < modulus d j t ∧ modulus d j t ≤ 2 ^ residueBits j := by
  rw [residueBits, pow_add, pow_one]
  cases t with
  | inl i =>
    change 0 < (2 : ℤ) * 2 ^ CircleKeys.visits d j i ∧
      2 * (2 : ℤ) ^ CircleKeys.visits d j i ≤ _
    exact ⟨by positivity, mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by decide) (CircleKeys.visits_le d j i)) (by decide)⟩
  | inr k =>
    change 0 < (2 : ℤ) ∧ 2 ≤ _
    exact ⟨by decide, le_mul_of_one_le_right (by decide) (one_le_pow₀ (by decide))⟩

theorem vectorKey_zero (x : Vec n) : vectorKey M order 0 x = digits 2 x := rfl

/-- On the auxiliary chain the upper block is empty, so even deep keys are parity. -/
theorem vectorKey_aux (A : Maps (15*0) m) (p : Fin n ≃ Fin (15*0) ⊕ Fin m)
    (j : ℕ) (x : Vec n) : vectorKey A p j x = digits 2 x := by
  by_cases hj : j = 0
  · subst j
    rfl
  funext i
  rw [vectorKey, ite_eq_right hj]
  change sheared A p x (p i) % modulus 0 j (p i) = x i % 2
  cases h : p i with
  | inl k => exact Fin.elim0 k
  | inr k =>
    change x (p.symm (.inr k)) % 2 = x i % 2
    rw [← h, Equiv.symm_apply_apply]

/-- Strict upper bound and nonnegativity justify the later conversion to natural digits. -/
theorem vectorKey_range (j : ℕ) (x : Vec n) (i : Fin n) :
    0 ≤ vectorKey M order j x i ∧ vectorKey M order j x i < (2 : ℤ) ^ residueBits j := by
  by_cases hj : j = 0
  · subst j
    change 0 ≤ x i % 2 ∧ x i % 2 < 2
    omega
  rw [vectorKey, ite_eq_right hj]
  obtain ⟨hp, hu⟩ := modulus_bounds j (order.toFun i)
  exact ⟨Int.emod_nonneg _ hp.ne', (Int.emod_lt_of_pos _ hp).trans_le hu⟩

end Range

end CVPRelease.RouteKey
