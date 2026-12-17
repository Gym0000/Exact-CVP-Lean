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
public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import LinftySVP.Algorithm.LinkedSourceBounds

@[expose] public section


/-! Keep numeric effective addresses separate from operand widths. Each
exact segment uses the clock of its own supported placed execution. -/
noncomputable section

namespace LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

open Structured

/-- The write target of the actual opcode, including the pointer in a store. -/
def writeTarget (m : Memory) : Instr → Option ℕ
  | .const d _ | .add d _ _ | .sub d _ _ | .mul d _ _ | .ediv d _ _ | .emod d _ _
    | .load d _ | .randBit d => some d
  | .store a _ => some (m a).toNat
  | .jmpPos .. | .halt => none

/-- Every active executed opcode writes only inside the given finite domain. -/
def WritePrefix (P : Program) (s : State) (steps : ℕ) (writes : Finset ℕ) : Prop :=
  ∀ k < steps, ∀ u ∈ (run P k s).support, u.halted=false →
    ∀ i, P[u.pc]?=some i → ∀ a, writeTarget u.mem i=some a → a∈writes

theorem step_outside (P : Program) (s t : State) (a : ℕ)
    (outside : s.halted=false → ∀ i, P[s.pc]?=some i → writeTarget s.mem i≠some a)
    (ht : t ∈ (step P s).support) : t.mem a=s.mem a := by
  by_cases stopped : s.halted=true
  · rw [step_halted P s stopped] at ht
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp ht
    rfl
  have running := Bool.eq_false_iff.mpr stopped
  cases hi : P[s.pc]? with
  | none =>
    simp only [step,FasterSVP.RAM.step,running, Bool.false_eq_true, ite_false, hi] at ht
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp ht
    rfl
  | some i =>
    have safe := outside running i hi
    cases i <;>
      simp only [step,FasterSVP.RAM.step,running,Bool.false_eq_true,ite_false,hi] at ht
    all_goals
      first
      | obtain ⟨bit,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
        simp only [writeTarget,ne_eq,Option.some.injEq] at safe
        simp only [FasterSVP.RAM.State.advance,Finsupp.update_apply,ite_eq_right (Ne.symm safe)]
      | obtain rfl := (PMF.mem_support_pure_iff _ _).mp ht
        first | rfl |
          simp only [writeTarget,ne_eq,Option.some.injEq] at safe
          simp only [FasterSVP.RAM.Instr.exec,FasterSVP.RAM.State.advance,Finsupp.update_apply,ite_eq_right (Ne.symm safe)]

theorem WritePrefix.frame {P : Program} {s : State} {steps : ℕ} {writes : Finset ℕ}
    (bounded : WritePrefix P s steps writes) (k : ℕ) (hk : k ≤ steps)
    (u : State) (hu : u ∈ (run P k s).support) : SameOutside writes s.mem u.mem := by
  intro a away
  induction k generalizing u with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hu
    rfl
  | succ k ih =>
    change k+1 ≤ steps at hk
    change u ∈ (run P (k+1) s).support at hu
    rw [run_add] at hu
    obtain ⟨p,hp,hu⟩ := (PMF.mem_support_bind_iff _ _ _).mp hu
    rw [run_one] at hu
    exact (step_outside P p u a (fun live i found hit =>
      away (bounded k (by omega) p hp live i found a hit)) hu).trans (ih (by omega) p hp)

end LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
