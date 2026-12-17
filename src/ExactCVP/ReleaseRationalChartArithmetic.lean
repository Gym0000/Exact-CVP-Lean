import ExactCVP.ReleaseScalarArithmetic

/-!
# Executable rational operations for chart coordinates

The integer arithmetic of the scalar sampler already computes reduced
fractions. A checked conversion supplies the proof fields of a Lean rational.
All calls in the chart have canonical inputs and outputs, including the
totalized divisions at zero.
-/

namespace CVPRelease.RationalChart

open Scalar (Fraction)
open Scalar.Fraction (encode)
open scoped Matrix

namespace Exact

def zero : ℚ := ⟨0, 1, Nat.ne_of_gt (Nat.zero_lt_succ 0), rfl⟩

theorem zero_eq : zero = 0 := rfl

/-- Read a reduced fraction. The fallback is unreachable on encoded rationals. -/
def decode (x : Fraction) : ℚ :=
  if hd : x.den ≠ 0 then
    if hg : Nat.gcd x.num.natAbs x.den = 1 then ⟨x.num, x.den, hd, hg⟩
    else zero
  else zero

theorem decode_encode (x : ℚ) : decode (encode x) = x := by
  have hg : Nat.gcd x.num.natAbs x.den = 1 := x.reduced
  rw [decode, Fraction.encode, dite_eq_left x.den_nz, dite_eq_left hg]

def integer (x : ℤ) : ℚ := decode (Fraction.integer x)
def neg (x : ℚ) : ℚ := decode (encode x).neg
def add (x y : ℚ) : ℚ := decode ((encode x).add (encode y))
def sub (x y : ℚ) : ℚ := decode ((encode x).sub (encode y))
def mul (x y : ℚ) : ℚ := decode ((encode x).mul (encode y))
def div (x y : ℚ) : ℚ := decode ((encode x).div (encode y))

theorem integer_eq (x : ℤ) : integer x = (x : ℚ) := by
  rw [integer, Fraction.integer_eq, decode_encode]

theorem neg_eq (x : ℚ) : neg x = -x := by
  rw [neg, Fraction.neg_eq, decode_encode]

theorem add_eq (x y : ℚ) : add x y = x + y := by
  rw [add, Fraction.add_eq, decode_encode]

theorem sub_eq (x y : ℚ) : sub x y = x - y := by
  rw [sub, Fraction.sub_eq, decode_encode]

theorem mul_eq (x y : ℚ) : mul x y = x * y := by
  rw [mul, Fraction.mul_eq, decode_encode]

theorem div_eq (x y : ℚ) : div x y = x / y := by
  rw [div, Fraction.div_eq, decode_encode]

/-- A fixed-order rational sum, also defined in dimension zero. -/
def sum : (n : ℕ) → (Fin n → ℚ) → ℚ
  | 0, _ => zero
  | n+1, f => add (f ⟨0, Nat.zero_lt_succ n⟩) (sum n fun i => f i.succ)

theorem sum_eq (n : ℕ) (f : Fin n → ℚ) : sum n f = ∑ i, f i := by
  induction n with
  | zero => simp [sum, zero_eq]
  | succ n ih =>
    rw [sum, add_eq, ih, Fin.sum_univ_succ]
    rfl

variable {m n : ℕ}

/-- Dot product of two rational vectors. -/
def dot (x y : Fin m → ℚ) : ℚ := sum m fun r => mul (x r) (y r)

theorem dot_eq (x y : Fin m → ℚ) : dot x y = x ⬝ᵥ y := by
  simp only [dot, sum_eq, mul_eq, dotProduct]

/-- Apply a rectangular rational matrix to integer coefficients. -/
def point (A : Matrix (Fin m) (Fin n) ℚ) (x : Fin n → ℤ) (r : Fin m) : ℚ :=
  dot (A r) fun j => integer (x j)

theorem point_eq (A : Matrix (Fin m) (Fin n) ℚ) (x : Fin n → ℤ) :
    point A x = A *ᵥ fun j => (x j : ℚ) := by
  funext r
  simp only [point, dot_eq, integer_eq, Matrix.mulVec]

/-- Compute the product with a square integer matrix in the original row space. -/
def change (A : Matrix (Fin m) (Fin n) ℚ) (D : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin m) (Fin n) ℚ :=
  fun r j => point A (fun i => D i j) r

theorem change_eq (A : Matrix (Fin m) (Fin n) ℚ) (D : Matrix (Fin n) (Fin n) ℤ) :
    change A D = A * (Int.castRingHom ℚ).mapMatrix D := by
  ext r j
  rw [change, point_eq]
  rfl

#print axioms zero
#print axioms decode
#print axioms integer
#print axioms neg
#print axioms add
#print axioms sub
#print axioms mul
#print axioms div
#print axioms sum
#print axioms dot
#print axioms point
#print axioms change
#print axioms zero_eq
#print axioms decode_encode
#print axioms integer_eq
#print axioms neg_eq
#print axioms add_eq
#print axioms sub_eq
#print axioms mul_eq
#print axioms div_eq
#print axioms sum_eq
#print axioms dot_eq
#print axioms point_eq
#print axioms change_eq

end Exact
end CVPRelease.RationalChart
