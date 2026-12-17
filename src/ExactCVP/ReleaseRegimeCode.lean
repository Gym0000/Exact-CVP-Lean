import CVP.Parameters
import ExactCVP.ReleaseScalarBoundsArithmetic

/-! # Integer tests for entering the recursive branch -/
namespace CVPRelease.Regime
open CVP.Parameters

def logarithm (n : ℕ) := ScalarBounds.bits (2*n-1)
def pad (n : ℕ) := if n = 0 then 0 else (n-1)/logarithm n + 1
def height (n : ℕ) := 24 * Nat.pow (logarithm n) 4

def main (c : CVP.Parameters.Schedule) (n : ℕ) : Bool :=
  decide (4 ≤ n) && decide (28 ≤ logarithm n) && decide (8 ≤ pad n) &&
    decide (8*(height n + 1) ≤ cold c n) &&
    decide ((2*height n+1)*height n+4 ≤ pad n)

end CVPRelease.Regime
