module

public import LinftySVP.Implementation.FractionNormalize
public import LinftySVP.Algorithm.StructuredSpec
public import LinftySVP.Algorithm.StructuredMemory
public import LinftySVP.Algorithm.Structured
public import LinftySVP.Preprocessing.RoundingArithmetic
public import LinftySVP.Implementation.RepresentationBounds
public import LinftySVP.Algorithm.StructuredEffects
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
public import LinftySVP.Implementation.MatrixParsingResources
public import LinftySVP.Literature.LLL
public import LinftySVP.WordRAM.CompilerCapacity
public import LinftySVP.Search.PrefixTableCost
public import LinftySVP.Implementation.PacketParsing
public import LinftySVP.Implementation.MatrixParsing
public import FastersvpLean.GDD26.Problem
public import FastersvpLean.GDD26.A4MathBounds
public import LinftySVP.Preprocessing.Geometry
public import FastersvpLean.GDD26.Hermite
public import FastersvpLean.GDD26.PreprocessingLemmas
public import FastersvpLean.GDD26.A4MathCompletion
public import FastersvpLean.GDD26.A4MathProjection
public import LinftySVP.Preprocessing.LLLGeometry
public import LinftySVP.Preprocessing.SizeReduction
public import LinftySVP.Preprocessing.BasisEncoding
public import LinftySVP.Preprocessing.RationalGS
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Data.Rat.Floor
public import Mathlib.LinearAlgebra.Matrix.Block
@[expose] public section


/-! Elementary growth bookkeeping for B07's existing explicit prices.
The witnesses are chosen before the entire input family. This file changes
no execution semantics and introduces no bound as an execution assumption. -/
noncomputable section
namespace LinftySVP.Preprocessing.ClosureB07Polynomial
open Algorithm Implementation

def Poly {α : Type*} (X : α → ℕ) (f : α → ℕ) : Prop :=
  ∃ C k : ℕ, ∀ a, f a ≤ C * X a ^ k

namespace Poly
variable {α : Type*} {X : α → ℕ} {f g : α → ℕ}

theorem add (hX : ∀ a, 1 ≤ X a) (hf : Poly X f) (hg : Poly X g) :
    Poly X (fun a => f a + g a) := by
  obtain ⟨C,k,hf⟩ := hf
  obtain ⟨D,l,hg⟩ := hg
  refine ⟨C+D,max k l,fun a => ?_⟩
  have h₁ := (hf a).trans (Nat.mul_le_mul_left C
    (Nat.pow_le_pow_right (hX a) (Nat.le_max_left k l)))
  have h₂ := (hg a).trans (Nat.mul_le_mul_left D
    (Nat.pow_le_pow_right (hX a) (Nat.le_max_right k l)))
  simpa only [Nat.add_mul] using Nat.add_le_add h₁ h₂
end Poly

namespace Exp
end Exp
end LinftySVP.Preprocessing.ClosureB07Polynomial
