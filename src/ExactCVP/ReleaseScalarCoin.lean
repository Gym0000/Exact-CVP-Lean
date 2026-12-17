import ExactCVP.ReleaseScalarArithmetic

/-! # Exact implementation of the rounded grid coin

Both finite series use the supplied term counts. The grid uses GDD's integer
bisection itself, with a test proved equal at every integer, including the two
clamped endpoints. No real number or probability measure enters the computation.
-/

namespace CVPRelease.Scalar.Coin

open Fraction GDD.Alg.Exact GDD.Alg.Exact.Numeric

def arctan (x : Fraction) (n : ℕ) : Fraction :=
  sum (fun i => (((natural 1).neg.pow i).mul (x.pow (2 * i + 1))).div
    (natural (2 * i + 1))) n

def machin (j : ℕ) : Fraction :=
  let n := 2 * (j + 1)
  let a := arctan ((natural 1).div (natural 5)) n
  let b := arctan ((natural 1).div (natural 239)) (n + 1)
  ((natural 16).mul a).sub ((natural 4).mul b)

def series (y : Fraction) (t : ℕ) : Fraction :=
  let z := (y.sub (natural 1)).div (y.add (natural 1))
  (natural 2).mul (sum (fun i => (z.pow (2 * i + 1)).div (natural (2 * i + 1))) t)

def logNat (m t : ℕ) : Fraction :=
  let k := Nat.log 2 m
  let a := (natural k).mul (series (natural 2) (t + 1 + bitLength k))
  a.add (series ((natural m).div ((natural 2).pow k)) (t + 1))

def logRat (x : Fraction) (t : ℕ) : Fraction :=
  (logNat x.num.natAbs (t + 1)).add (logNat x.den (t + 1)).neg

def scaledPi (x : Fraction) (t : ℕ) : Fraction :=
  x.neg.mul (machin (t + bitLength x.neg.num.natAbs))

def test (x : Fraction) (a : ℕ) (i : ℤ) : Bool :=
  if i ≤ 0 then true else if Int.pow 2 (a + 1) ≤ i then false else
    let y := (integer i).div ((natural 2).pow (a + 1))
    (logRat y (a + 2)).le (scaledPi x (a + 2))

def rounded (h : ℕ) (x : Fraction) : ℕ :=
  let a := h + 1
  let u := bisect (test x a) (0, Int.pow 2 (a + 1)) (a + 1)
  (u.endpoints.1.toNat + 2) / 4

theorem arctan_eq (x : ℚ) (n : ℕ) :
    arctan (encode x) n = encode (GDD.External.Pi.arctanPartialSum x n) := by
  simp only [arctan, natural_eq, Nat.cast_one, neg_eq, pow_eq, mul_eq, div_eq,
    sum_eq, GDD.External.Pi.arctanPartialSum]

theorem machin_eq (j : ℕ) : machin j = encode (piA j) := by
  simp only [machin, natural_eq, Nat.cast_one, Nat.cast_ofNat, div_eq, arctan_eq,
    mul_eq, sub_eq, piA, GDD.External.Pi.lo]

theorem series_eq (y : ℚ) (t : ℕ) :
    series (encode y) t = encode (logSeriesA y t) := by
  simp only [series, natural_eq, Nat.cast_one, Nat.cast_ofNat, sub_eq, add_eq, div_eq,
    pow_eq, sum_eq, mul_eq, logSeriesA, GDD.FiniteCode.BM.logSeries]

theorem logNat_eq (m t : ℕ) : logNat m t = encode (logNatA m t) := by
  simp only [logNat, natural_eq, Nat.cast_ofNat, pow_eq, div_eq, series_eq, mul_eq,
    add_eq, bitLength_eq, logNatA, addA, scaleA, Rat.num_natCast, Int.natAbs_natCast]

theorem logRat_eq (x : ℚ) (t : ℕ) : logRat (encode x) t = encode (logA x t) := by
  simp only [logRat, logNat_eq, neg_eq, add_eq, logA, addA, negA]
  rfl

theorem scaledPi_eq (x : ℚ) (t : ℕ) :
    scaledPi (encode x) t = encode (scaleA (-x) piA t) := by
  simp only [scaledPi, neg_eq, machin_eq, bitLength_eq, mul_eq, scaleA]
  rfl

theorem test_eq (x : ℚ) (a : ℕ) : test (encode x) a = gridTestA (scaleA (-x) piA) a := by
  funext i
  simp only [test, integer_eq, natural_eq, Nat.cast_ofNat, pow_eq, div_eq,
    logRat_eq, scaledPi_eq, le_eq, gridTestA, gridWord]
  rfl

theorem rounded_eq (h : ℕ) (x : ℚ) : rounded h (encode x) = G2.CVPBridge.roundedCoin h x := by
  rw [rounded, test_eq]
  rfl

end CVPRelease.Scalar.Coin
