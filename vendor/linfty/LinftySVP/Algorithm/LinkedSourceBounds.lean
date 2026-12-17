module

public import LinftySVP.Algorithm.StructuredEffects
public import LinftySVP.Algorithm.StructuredSpec
public import LinftySVP.Algorithm.StructuredMemory
public import LinftySVP.Algorithm.Structured
public import LinftySVP.Preprocessing.RoundingArithmetic
public import LinftySVP.Implementation.RepresentationBounds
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
public import LinftySVP.Implementation.FractionNormalize
public import LinftySVP.WordRAM.CompilerCapacity

@[expose] public section


/-! Source operands compose along intervals of the same physical program.

The splitting equation below is an actual execution boundary, rather than
an independently supplied description of a returned memory. In particular a
declared fuel upper bound is not treated as an exact return count. Every
prefix and every continuation keeps the same caller program `P`.
-/

noncomputable section

namespace LinftySVP.Algorithm.LinkedBounds

open Structured

/-- Local bounds on exactly the instructions executed during one interval.
There is deliberately no initial-tail field: tails are proved once at the
original physical input, and only writes below the real capacity preserve it. -/
def PrefixBounds (P : Program) (s : State) (steps cells width : ℕ) : Prop :=
  ∀ k < steps, ∀ u ∈ (run P k s).support, u.halted = false →
    ∀ i, P[u.pc]? = some i → WordRAM.Compiler.InstructionBounds cells width u.mem i

theorem instruction_mono {m : Memory} {i : Instr} {cells width cells' width' : ℕ}
    (h : WordRAM.Compiler.InstructionBounds cells width m i)
    (hc : cells ≤ cells') (hw : width ≤ width') :
    WordRAM.Compiler.InstructionBounds cells' width' m i := by
  cases i <;> simp only [WordRAM.Compiler.InstructionBounds] at h ⊢
  all_goals first | omega | trivial

theorem PrefixBounds.mono {P : Program} {s : State} {steps cells width cells' width' : ℕ}
    (h : PrefixBounds P s steps cells width) (hc : cells ≤ cells') (hw : width ≤ width') :
    PrefixBounds P s steps cells' width' := by
  intro k hk u hu hr i hi
  exact instruction_mono (h k hk u hu hr i hi) hc hw

/-- A support-wise exact breakpoint suffices; no probabilities are changed
and no continuation of another source program is substituted. -/
theorem PrefixBounds.append {P : Program} {s : State} {first second cells width : ℕ}
    {boundary : PMF State}
    (hrun : run P first s = boundary)
    (ha : PrefixBounds P s first cells width)
    (hb : ∀ t ∈ boundary.support, PrefixBounds P t second cells width) :
    PrefixBounds P s (first + second) cells width := by
  intro k hk u hu hr i hi
  by_cases hfirst : k < first
  · exact ha k hfirst u hu hr i hi
  · have hsplit : k = first + (k - first) := by omega
    rw [hsplit, run_add, hrun] at hu
    obtain ⟨t,ht,hu⟩ := (PMF.mem_support_bind_iff _ _ _).mp hu
    exact hb t ht (k-first) (by omega) u hu hr i hi

end LinftySVP.Algorithm.LinkedBounds
