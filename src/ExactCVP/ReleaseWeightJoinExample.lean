import ExactCVP.ReleaseWeightJoinBoundary

/-!
# A projected instance with exact cutoff equality

One pivot on diag(2,1) leaves a cleared column (0,4), target (0,4) and scale 4.
The signed children -2, 1, 4, 1 give unreduced scores 144/16, 0/16, 144/16, 0/16.
For Q = 9/7 and b = 7 both positive scores are exactly at the cutoff.
-/

namespace CVPRelease.WeightJoin

open LinftySVP.Algorithm (Memory bits addressBits State Program Instr run instructionCost space init)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open WeighAll (Fraction)
open Spec (Basis Coeff)

namespace Boundary

def matrix : Basis 2 (15*0+2) := Matrix.of ![![2,0], ![0,1]]
def target : Fin 2 → ℚ := ![1,1]
def rows : List (Coeff (15*0+2-1)) := [![-2], ![1], ![4], ![1]]
def variance : ℚ := ⟨9, 7, by decide, by decide⟩

theorem rank : LinearIndependent ℚ matrix.col := by
  apply Matrix.linearIndependent_cols_of_det_ne_zero
  rw [Matrix.det_fin_two]
  norm_num [matrix]

theorem pos : 0 < rows.length := by decide

theorem projected :
    GramScale.common matrix target 1 = 4 ∧
    GramScale.array matrix target 1 0 0 = 0 ∧ GramScale.array matrix target 1 1 0 = 4 ∧
    (GramScale.tab matrix target 1).target 0 = 0 ∧ (GramScale.tab matrix target 1).target 1 = 4 :=
  by decide

theorem raw_values :
    GramScale.numerator matrix target 1 (rows.get (0 : Fin 4)) = 144 ∧
    GramScale.numerator matrix target 1 (rows.get (1 : Fin 4)) = 0 ∧
    GramScale.numerator matrix target 1 (rows.get (2 : Fin 4)) = 144 ∧
    GramScale.numerator matrix target 1 (rows.get (3 : Fin 4)) = 0 := by decide

theorem fits : Bounds matrix target 1 rows variance 3 3 4 := by
  refine ⟨?_, ?_, ?_, by decide, by decide⟩
  · intro i j
    change Fin 1 at j
    fin_cases i <;> fin_cases j <;> decide
  · intro i
    fin_cases i <;> decide
  · intro i j
    change Fin 4 at i
    change Fin 1 at j
    fin_cases i <;> fin_cases j <;> decide

def values : Fin 4 → ℚ := ![9,0,9,0]

theorem score_eq : RationalReader.score (k := 1) matrix target rows.get = values := by
  rw [← Weighted.values target matrix rank (by decide : 1 ≤ 15*0+2)]
  funext i
  change Fin 4 at i
  fin_cases i <;> decide

def table : Suffix.Table 4 := ReverseRAM.seriesTable (k := 1) matrix target rows pos variance 1

theorem reference : table = IntegerTable.build values pos variance 7 := by
  unfold table ReverseRAM.seriesTable
  rw [score_eq]
  rfl

theorem cutoff :
    (7 : ℤ) * IntegerTable.exponentDen 9 0 variance = IntegerTable.exponentNum 9 0 variance :=
  by decide

theorem lookup_eq : Suffix.lookup table 0 = 0 ∧ Suffix.lookup table 1 = 128 ∧
    Suffix.lookup table 2 = 0 ∧ Suffix.lookup table 3 = 128 := by
  rw [reference]
  exact ⟨IntegerTable.lookup_cutoff values pos variance 7 (by decide) 0 (by decide),
    IntegerTable.lookup_min values pos variance 7 (by decide) 1 (by decide),
    IntegerTable.lookup_cutoff values pos variance 7 (by decide) 2 (by decide),
    IntegerTable.lookup_min values pos variance 7 (by decide) 3 (by decide)⟩

theorem list_eq : List.ofFn (Suffix.lookup table) = [0,128,0,128] := by
  obtain ⟨a,b,c,d⟩ := lookup_eq
  change [Suffix.lookup table 0, Suffix.lookup table 1, Suffix.lookup table 2,
    Suffix.lookup table 3] = _
  rw [a,b,c,d]

end Boundary

#print axioms Boundary.rank
#print axioms Boundary.pos
#print axioms Boundary.fits
#print axioms Boundary.projected
#print axioms Boundary.raw_values
#print axioms Boundary.score_eq
#print axioms Boundary.reference
#print axioms Boundary.cutoff
#print axioms Boundary.lookup_eq
#print axioms Boundary.list_eq
end CVPRelease.WeightJoin
