/-!
# Integer recurrences for a dyadic Gaussian coin

All fractions are unreduced. Both loops advance by one term at a time.
Only the last rounding uses a quotient. The exponent is supplied by its
nonnegative numerator and strictly positive denominator.
-/
namespace CVPRelease.Series

structure Atan where
  num : Int
  den : Int
  power : Int
  odd : Int
  sign : Int

def Atan.start (c : Int) : Atan := ⟨0,1,c,1,1⟩

def Atan.step (c : Int) (a : Atan) : Atan :=
  let t := a.odd * a.power
  ⟨a.num * t + a.sign * a.den, a.den * t, a.power * (c*c), a.odd + 2, -a.sign⟩

def atan (c : Int) : Nat → Atan
  | 0 => .start c
  | k+1 => (atan c k).step c

def piRatio (j : Nat) : Int × Int :=
  let k := 2*(j+1)
  let a := atan 5 k
  let b := atan 239 (k+1)
  (16*a.num*b.den - 4*b.num*a.den, a.den*b.den)

structure ExpSum where
  num : Int
  den : Int
  power : Int
  index : Int

def ExpSum.start : ExpSum := ⟨1,1,1,0⟩

def ExpSum.step (u v : Int) (a : ExpSum) : ExpSum :=
  let i := a.index + 1
  let t := v*i
  let f := a.power*u
  ⟨a.num*t + f, a.den*t, f, i⟩

def partialSum (u v : Int) : Nat → ExpSum
  | 0 => .start
  | k+1 => (partialSum u v k).step u v

def terms (h : Nat) : Nat := 10*(h+1)
def precision (h : Nat) : Nat := 2*h+6

def round (h : Nat) (a : ExpSum) : Nat :=
  ((Int.ofNat (Nat.pow 2 (h+1)) * a.den + a.num) / (2 * a.num)).toNat

def coin (h : Nat) (x y : Int) : Nat :=
  if Int.ofNat h * y ≤ x then 0
  else
    let t := piRatio (precision h)
    round h (partialSum (x*t.1) (y*t.2) (terms h))

end CVPRelease.Series
