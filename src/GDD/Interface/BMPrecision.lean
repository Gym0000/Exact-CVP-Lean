module

public import Mathlib.Data.Nat.Log

/-! Integer precision and prefix lengths used by BM. -/

public section

namespace GDD.FiniteCode

/-- Truncation threshold for the inverse normal CDF. -/
@[expose] def truncation (L : ℕ) : ℕ := 2 * L + 2

/-- Number of fractional bits for generated and normalized coordinates. -/
@[expose] def coordinateBits (d L : ℕ) : ℕ := (d + 2) * (10 + 4 * L) + (8 + 4 * L)

/-- Number of independent uniform bits per generated coordinate.
The quadratic term pays for the inverse CDF on the truncation interval. -/
@[expose] def prefixBits (d L : ℕ) : ℕ := coordinateBits d L + 4 * truncation L ^ 2 + 8 + L

namespace BM

/-- Prefix length per uniform draw at coordinate precision `p` and radial guard `2⁻ᴸ`. -/
@[expose] def pairPrefixBits (p L : ℕ) : ℕ := p + 2 * L + 10

abbrev PrefixPair (l : ℕ) := Fin (2 ^ l) × Fin (2 ^ l)

/-- Working precision from the paper. It depends on the output grid and
the radial guard exponent. -/
@[expose] def evaluationBits (p L : ℕ) : ℕ := p + 8 * L + 32

end BM
end GDD.FiniteCode

@[expose] public section
namespace GDD.Forest

/-- Integer specialization of the BM accuracy schedule at a dyadic failure share. -/
def bmScale (bits d D U : ℕ) := 8 + d + bits + Nat.clog 2 (D+1) + Nat.clog 2 (U+2)

def bmCoordinates (bits d D U : ℕ) := GDD.FiniteCode.coordinateBits d (bmScale bits d D U)

def bmPrefix (bits d D U : ℕ) :=
  GDD.FiniteCode.BM.pairPrefixBits (bmCoordinates bits d D U) (bmScale bits d D U)

end GDD.Forest
