import ExactCVP.ReleaseSplit
import ExactCVP.ReleaseWire
import CVP.ListBridge
import CVP.Recombination
import Mathlib

/-!
# Coefficients and integer rows for the two translates

All operations on coefficient digits and the integer tables are executable.
Only the original rectangle and target enter the product of denominators.
The two endpoints of a midpoint and the two endpoints of a half-difference
are independent inputs.
-/

namespace CVPRelease.Twice

open Spec CVPBase.Distance

variable {m n : ℕ}

/-- The first or the second translate carries the entire target. -/
def Placement (t t₁ t₂ : Fin m → ℚ) : Prop :=
  (t₁ = t ∧ t₂ = 0) ∨ (t₁ = 0 ∧ t₂ = t)

namespace Placement

variable {t t₁ t₂ : Fin m → ℚ}

theorem left (t : Fin m → ℚ) : Placement t t 0 := .inl ⟨rfl, rfl⟩

theorem right (t : Fin m → ℚ) : Placement t 0 t := .inr ⟨rfl, rfl⟩

theorem sum (p : Placement t t₁ t₂) : t₁ + t₂ = t := by
  rcases p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

theorem divides (p : Placement t t₁ t₂) (B : Basis m n) (i : Fin m) :
    (t₁ i).den ∣ denominator B t ∧ (t₂ i).den ∣ denominator B t := by
  rcases p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [target_dvd]

end Placement

/-- Remainders in {0,1}, also for negative differences. -/
def label (a a' : Coeff n) : Coeff n := fun j => (a j - a' j) % 2

theorem label_eq (a a' : Coeff n) : label a a' = CVP.NearTable.parity (a - a') := rfl

/-- The integer part contributed by the two ordered pairs. -/
def half (a a' c c' : Coeff n) : Coeff n :=
  fun j => (a j + a' j + c j - c' j) / 2

/-- Decode the triple in the original basis, including both half-shifts. -/
def recover (h a a' c c' b : Coeff n) : Coeff n :=
  fun j => half a a' c c' j + b j + h j

variable {a a' c c' : Coeff n}

/-- The digit test is necessary and sufficient for exact coordinate division. -/
theorem label_iff_exact :
    label a a' = label c c' ↔
      ∀ j, 2 * half a a' c c' j = a j + a' j + c j - c' j := by
  constructor
  · intro e j
    have hj := congrFun e j
    unfold label at hj
    unfold half
    omega
  · intro e
    funext j
    have hj := e j
    unfold half at hj
    unfold label
    omega

theorem even_numerator (e : label a a' = label c c') (j : Fin n) :
    2 ∣ a j + a' j + c j - c' j :=
  ⟨half a a' c c' j, (label_iff_exact.mp e j).symm⟩

theorem twice_recover (e : label a a' = label c c') (h b : Coeff n) (j : Fin n) :
    2 * recover h a a' c c' b j =
      (a j + a' j + h j) + (c j - c' j) + (2 * b j + h j) := by
  have := label_iff_exact.mp e j
  unfold recover
  omega

/-- Using the same ordered pair on both sides returns its first endpoint. -/
theorem recover_self (h a a' b : Coeff n) :
    recover h a a' a a' b = a + b + h := by
  funext j
  have := twice_recover (a := a) (a' := a') rfl h b j
  simp only [Pi.add_apply]
  omega

/-- Compute the single product by iterating over the original input. -/
def inputDen (B : Basis m n) (t : Fin m → ℚ) : ℕ :=
  (List.ofFn fun i => (t i).den *
    (List.ofFn fun j => (B i j).den).foldr (· * ·) 1).foldr (· * ·) 1

theorem inputDen_eq (B : Basis m n) (t : Fin m → ℚ) :
    inputDen B t = denominator B t := by
  simp only [inputDen, ← List.prod_eq_foldr, List.prod_ofFn, denominator]

/-- Shared integer input for all the rows, regardless of the table lengths. -/
structure Cleared (m n : ℕ) where
  matrix : Fin m → Fin n → ℤ
  first : Fin m → ℤ
  second : Fin m → ℤ

def prepare (B : Basis m n) (t t₁ t₂ : Fin m → ℚ) : Cleared m n :=
  let d := inputDen B t
  ⟨fun i j => clear d (B i j), fun i => clear d (t₁ i), fun i => clear d (t₂ i)⟩

namespace Cleared

variable (C : Cleared m n)

/-- One integer matrix-vector multiplication. -/
def image (x : Coeff n) : Fin m → ℤ := fun i =>
  (List.ofFn fun j => C.matrix i j * x j).foldr (· + ·) 0

theorem image_eq (x : Coeff n) (i : Fin m) :
    C.image x i = ∑ j, C.matrix i j * x j := by
  rw [image, ← List.sum_eq_foldr, List.sum_ofFn]

/-- Midpoint row at scale twice the input denominator. -/
def W' (h a a' : Coeff n) : Fin m → ℤ :=
  fun i => C.image (fun j => a j + a' j + h j) i - 2 * C.first i

/-- Half-difference row. Both the shift and target cancel. -/
def Z' (c c' : Coeff n) : Fin m → ℤ :=
  C.image (fun j => c j - c' j)

/-- Second-list row with one half-shift. -/
def V' (h b : Coeff n) : Fin m → ℤ :=
  fun i => C.image (fun j => 2 * b j + h j) i - 2 * C.second i

end Cleared

#print axioms label
#print axioms half
#print axioms recover
#print axioms inputDen
#print axioms prepare
#print axioms Cleared.image
#print axioms Cleared.W'
#print axioms Cleared.Z'
#print axioms Cleared.V'
#print axioms label_iff_exact
#print axioms twice_recover
#print axioms recover_self
#print axioms inputDen_eq

end CVPRelease.Twice
