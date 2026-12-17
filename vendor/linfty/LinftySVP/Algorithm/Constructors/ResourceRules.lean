module

public import LinftySVP.Algorithm.StructuredEffects
public import LinftySVP.Algorithm.StructuredSpec
public import LinftySVP.Algorithm.StructuredMemory
public import LinftySVP.Implementation.RepresentationBounds
public import LinftySVP.Implementation.FractionNormalize
public import LinftySVP.Algorithm.Structured
public import LinftySVP.Preprocessing.RoundingArithmetic
public import LinftySVP.Preprocessing.MatrixEncoding
public import LinftySVP.Preprocessing.NatEncoding
public import LinftySVP.Algorithm.TimeCap
public import LinftySVP.Algorithm.Specification
public import FastersvpLean.GDD26.A4MathCompletion
public import LinftySVP.Algorithm.Specification
public import LinftySVP.Algorithm.SpaceFromTime
public import LinftySVP.Preprocessing.Encoding
public import LinftySVP.Algorithm.Scales
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import LinftySVP.Search.PrefixTableCost
@[expose] public section


/-! Source obligations from phase-indexed invariants. Effective dense addresses
are separate from sparse peak and from the widths needed to price a load. -/

noncomputable section

namespace LinftySVP.Algorithm.Constructors.Resources
open Structured

/-- Physical source endpoints and local backend operand widths are metadata,
separate from both charged time and the sparse memory measure. -/
structure Envelope where
  cells : ℕ
  width : ℕ

end LinftySVP.Algorithm.Constructors.Resources
