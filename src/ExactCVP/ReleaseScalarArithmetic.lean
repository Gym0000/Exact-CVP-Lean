import G2.ScalarRounded
import ExactCVP.ReleaseDrawLaw

/-!
# Integer arithmetic for the rational part of the reader

Lean's rational arithmetic includes proofs that the stored fractions are reduced.
Here the executable operations store only the two integers. The lemmas relate them
to the *same reduced numerators and denominators*, since the precision schedule in
the rounded coin inspects those integers. They make no claim about running time.
-/

namespace CVPRelease.Scalar

structure Fraction where
  num : ℤ
  den : ℕ

namespace Fraction

def encode (x : ℚ) : Fraction := ⟨x.num, x.den⟩

def integer (z : ℤ) : Fraction := ⟨z, 1⟩

def natural (n : ℕ) : Fraction := integer n

/-- Zero denominator has the same totalized value as rational division by zero. -/
def reduce (z : ℤ) (d : ℕ) : Fraction :=
  if d = 0 then integer 0
  else
    let g := z.natAbs.gcd d
    ⟨z / (g : ℤ), d / g⟩

def ratio (z : ℤ) : ℤ → Fraction
  | .ofNat d => reduce z d
  | .negSucc d => reduce (-z) (d + 1)

def neg (x : Fraction) : Fraction := ⟨-x.num, x.den⟩

def add (x y : Fraction) : Fraction :=
  reduce (x.num * y.den + y.num * x.den) (x.den * y.den)

def sub (x y : Fraction) : Fraction := x.add y.neg

def mul (x y : Fraction) : Fraction := reduce (x.num * y.num) (x.den * y.den)

def div (x y : Fraction) : Fraction := ratio (x.num * y.den) (x.den * y.num)

def pow (x : Fraction) (n : ℕ) : Fraction := ⟨Int.pow x.num n, Nat.pow x.den n⟩

def le (x y : Fraction) : Bool := decide (x.num * y.den ≤ y.num * x.den)

def floor (x : Fraction) : ℤ := x.num / x.den

def ceil (x : Fraction) : ℤ := -x.neg.floor

def ceilNat (x : Fraction) : ℕ := x.ceil.toNat

/-- Rounding ties upward before negation implements the shifted mode convention. -/
def nearest (x : Fraction) : ℤ := (x.add ((natural 1).div (natural 2))).floor

/-- Finite series for the numerical subroutines. -/
def sum (f : ℕ → Fraction) : ℕ → Fraction
  | 0 => integer 0
  | n + 1 => (sum f n).add (f n)

theorem integer_eq (z : ℤ) : integer z = encode (z : ℚ) := by
  simp [integer, encode]

theorem natural_eq (n : ℕ) : natural n = encode (n : ℚ) := by
  simp [natural, integer_eq]

theorem reduce_eq (z : ℤ) (d : ℕ) : reduce z d = encode (mkRat z d) := by
  by_cases hd : d = 0
  · subst d
    rfl
  · rw [reduce, ite_eq_right hd, ← Rat.normalize_eq_mkRat hd, Rat.normalize_eq]
    rfl

theorem ratio_eq (z d : ℤ) : ratio z d = encode (Rat.divInt z d) := by
  cases d with
  | ofNat d => exact reduce_eq z d
  | negSucc d =>
    rw [ratio, reduce_eq, ← Rat.normalize_eq_mkRat (Nat.succ_ne_zero d)]
    rfl

theorem neg_eq (x : ℚ) : (encode x).neg = encode (-x) := rfl

theorem add_eq (x y : ℚ) : (encode x).add (encode y) = encode (x + y) := by
  rw [add, reduce_eq, Rat.add_def, Rat.normalize_eq_mkRat]
  rfl

theorem sub_eq (x y : ℚ) : (encode x).sub (encode y) = encode (x - y) := by
  rw [sub, neg_eq, add_eq, sub_eq_add_neg]

theorem mul_eq (x y : ℚ) : (encode x).mul (encode y) = encode (x * y) := by
  rw [mul, reduce_eq, Rat.mul_eq_mkRat]
  rfl

theorem div_eq (x y : ℚ) : (encode x).div (encode y) = encode (x / y) := by
  rw [div, ratio_eq, Rat.div_def']
  rfl

theorem pow_eq (x : ℚ) (n : ℕ) : (encode x).pow n = encode (x ^ n) := by
  rw [Rat.pow_def]
  rfl

theorem le_eq (x y : ℚ) : (encode x).le (encode y) = decide (x ≤ y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [le, encode, decide_eq_true_eq, Rat.le_iff]
  exact decide_eq_true_iff

theorem floor_eq (x : ℚ) : (encode x).floor = ⌊x⌋ := (Rat.floor_def x).symm

theorem ceil_eq (x : ℚ) : (encode x).ceil = ⌈x⌉ := by
  rw [ceil, neg_eq, floor_eq, Int.floor_neg, neg_neg]

theorem ceilNat_eq (x : ℚ) : (encode x).ceilNat = ⌈x⌉₊ := by
  rw [ceilNat, ceil_eq, Int.ceil_toNat]

theorem nearest_eq (x : ℚ) : (encode x).nearest = round x := by
  simp only [nearest, natural_eq, Nat.cast_one, Nat.cast_ofNat, div_eq, add_eq, floor_eq, round_eq]

theorem sum_eq (f : ℕ → ℚ) (n : ℕ) :
    sum (fun i => encode (f i)) n = encode (∑ i ∈ Finset.range n, f i) := by
  induction n with
  | zero => simp [sum, integer_eq]
  | succ n ih => rw [sum, ih, add_eq, Finset.sum_range_succ]

end Fraction

/-- Bit length using the integer logarithm, also at zero. -/
def bitLength (n : ℕ) : ℕ := if n = 0 then 0 else Nat.log 2 n + 1

theorem bitLength_eq (n : ℕ) : bitLength n = n.size := by
  by_cases hn : n = 0
  · simp [bitLength, hn]
  rw [bitLength, ite_eq_right hn]
  exact Nat.le_antisymm (Nat.lt_size.mpr (Nat.pow_log_le_self 2 hn))
    (Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) n))

end CVPRelease.Scalar
