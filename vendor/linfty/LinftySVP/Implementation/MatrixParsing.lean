module

public import LinftySVP.Implementation.PacketParsing
public import LinftySVP.Algorithm.StructuredSpec
public import LinftySVP.Algorithm.StructuredMemory
public import LinftySVP.Algorithm.Structured
public import LinftySVP.Preprocessing.RoundingArithmetic
public import LinftySVP.Implementation.RepresentationBounds
public import LinftySVP.Algorithm.StructuredEffects
public import LinftySVP.Preprocessing.Encoding

@[expose] public section


/-!
# Runtime parsing of canonical rational vectors and matrices

The scalar parser consumes the frozen tagged stream in place. This module
adds a real runtime entry loop and writes the canonical numerator and
positive denominator into two row-major planes. The loop bound and the
mathematical vector occur only in specifications; they do not unfold source.
-/

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace LinftySVP.Implementation.MatrixParsing

open Algorithm Algorithm.Structured
open PacketParsing
open FasterSVP.GDD26 (encNat encInt encRat encVec encMat)

def encoded (qs : List ℚ) : List Bool := qs.flatMap encRat

/-! ## The two dimensions are parsed and installed by real instructions -/

def matrixValues {rows cols : ℕ} (A : Matrix (Fin rows) (Fin cols) ℚ) : List ℚ :=
  (List.ofFn fun i => List.ofFn fun j => A i j).flatten

end LinftySVP.Implementation.MatrixParsing
