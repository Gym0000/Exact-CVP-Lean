import ReleaseSpec
import Mathlib

/-!
# Executable rational arithmetic for the metric factorization

Lean's ordinary rational operations use number-theoretic proofs in their
implementations. Here a gcd reduction followed by two decidable checks gives
the same canonical rationals with axiom-free executable definitions. The
lemmas below let the linear algebra use ordinary field operations throughout.
-/

namespace CVPRelease.MetricFactor.Arithmetic

/-- Constants constructed directly in reduced form. -/
def zero : ℚ := Rat.mk' 0 1
def one : ℚ := Rat.mk' 1 1

theorem zero_eq : zero = 0 := rfl
theorem one_eq : one = 1 := rfl

/-- Read a reduced fraction. Invalid encodings return zero. -/
def checked (p : ℤ) (q : ℕ) : ℚ :=
  if h : q = 0 then zero else
    if c : p.natAbs.gcd q = 1 then ⟨p, q, h, c⟩ else zero

theorem checked_num_den (x : ℚ) : checked x.num x.den = x := by
  have c : x.num.natAbs.gcd x.den = 1 := x.reduced
  rw [checked, dite_eq_right x.den_nz, dite_eq_left c]

/-- Reduce by the gcd, following the rational field's convention at zero. -/
def reduce (p : ℤ) (q : ℕ) : ℚ :=
  let g := p.natAbs.gcd q
  checked (p / (g : ℤ)) (q / g)

theorem reduce_eq (p : ℤ) (q : ℕ) : reduce p q = mkRat p q := by
  by_cases hz : q = 0
  · subst q
    simp [reduce, checked, mkRat, zero]
  · rw [mkRat, dite_eq_right hz, ← checked_num_den (Rat.normalize p q hz),
      Rat.num_normalize, Rat.den_normalize]
    rfl

/-- Move a negative denominator's sign to the numerator before reduction. -/
def fraction (p : ℤ) : ℤ → ℚ
  | .ofNat q => reduce p q
  | .negSucc q => reduce (-p) (q + 1)

theorem fraction_eq (p q : ℤ) : fraction p q = Rat.divInt p q := by
  cases q with
  | ofNat q => exact reduce_eq p q
  | negSucc q =>
    change reduce (-p) (q + 1) = Rat.divInt p (-((q + 1 : ℕ) : ℤ))
    rw [Rat.divInt_neg, Rat.divInt_ofNat, reduce_eq]

def add (x y : ℚ) : ℚ :=
  fraction (x.num * y.den + y.num * x.den) ((x.den : ℤ) * y.den)

def sub (x y : ℚ) : ℚ :=
  fraction (x.num * y.den - y.num * x.den) ((x.den : ℤ) * y.den)

def mul (x y : ℚ) : ℚ :=
  fraction (x.num * y.num) ((x.den : ℤ) * y.den)

def div (x y : ℚ) : ℚ :=
  fraction (x.num * y.den) ((x.den : ℤ) * y.num)

theorem add_eq (x y : ℚ) : add x y = x + y := by
  rw [add, fraction_eq, ← Rat.divInt_add_divInt _ _ (Int.ofNat_ne_zero.mpr x.den_nz)
    (Int.ofNat_ne_zero.mpr y.den_nz), Rat.num_divInt_den, Rat.num_divInt_den]

theorem sub_eq (x y : ℚ) : sub x y = x - y := by
  rw [sub, fraction_eq, ← Rat.divInt_sub_divInt _ _ (Int.ofNat_ne_zero.mpr x.den_nz)
    (Int.ofNat_ne_zero.mpr y.den_nz), Rat.num_divInt_den, Rat.num_divInt_den]

theorem mul_eq (x y : ℚ) : mul x y = x * y := by
  rw [mul, fraction_eq, ← Rat.divInt_mul_divInt, Rat.num_divInt_den, Rat.num_divInt_den]

theorem div_eq (x y : ℚ) : div x y = x / y := by
  rw [div, fraction_eq, ← Rat.divInt_div_divInt, Rat.num_divInt_den, Rat.num_divInt_den]

variable {n : ℕ}

/-- Index of the leading entry of a nonempty vector. -/
def first : Fin (n + 1) := ⟨0, Nat.succ_pos _⟩

theorem first_eq : (first : Fin (n + 1)) = 0 := rfl

/-- Prepend an entry, using only the natural-number inequality on the index. -/
def prepend {α : Type} (x : α) (xs : Fin n → α) : Fin (n + 1) → α
  | ⟨0, _⟩ => x
  | ⟨i + 1, h⟩ => xs ⟨i, Nat.lt_of_succ_lt_succ h⟩

theorem prepend_zero {α : Type} (x : α) (xs : Fin n → α) : prepend x xs 0 = x := rfl

theorem prepend_succ {α : Type} (x : α) (xs : Fin n → α) (i : Fin n) :
    prepend x xs i.succ = xs i := rfl

/-- Finite dot product by recursion on the number of coordinates. -/
def dot : {k : ℕ} → (Fin k → ℚ) → (Fin k → ℚ) → ℚ
  | 0, _, _ => zero
  | _ + 1, x, y => add (mul (x first) (y first)) (dot (Fin.tail x) (Fin.tail y))

theorem dot_eq (x y : Fin n → ℚ) : dot x y = dotProduct x y := by
  induction n with
  | zero => simp [dot, zero_eq, dotProduct]
  | succ n ih =>
    rw [dot, add_eq, mul_eq, first_eq, ih]
    simp only [dotProduct, Fin.sum_univ_succ, Fin.tail]

end CVPRelease.MetricFactor.Arithmetic
