import ExactCVP.ReleaseScaledWeightsReader

/-!
# A column reduction that changes the denominator product

Subtract the first column from the second. The product of the reduced
denominators drops from four to two. After the first pivot, the resident
scale is sixteen while the scale from clearing again would be two.
-/

namespace CVPRelease.ScaledWeights.Boundary

open GramRebase (multiply projected scale)
open Spec (Basis)
open WeightJoin.Boundary (target rows variance pos)

def half : ℚ := ⟨1,2,by decide,by decide⟩

def before : Basis 2 (15*0+2) := Matrix.of ![![half,half], ![0,1]]
def after : Basis 2 (15*0+2) := Matrix.of ![![half,0], ![0,1]]
def change : Tiny.Change (15*0+2) := Matrix.of ![![1,-1], ![0,1]]

def X := multiply (GramScale.columns before target) change
def y := GramScale.rhs before target

theorem update : before * change.map (Int.castRingHom ℚ) = after := by
  ext i j
  change (∑ a : Fin 2, before i a * (change.map (Int.castRingHom ℚ)) a j) = after i j
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_two, before, change, after]

theorem rank : LinearIndependent ℚ after.col := by
  apply Matrix.linearIndependent_cols_of_det_ne_zero
  rw [Matrix.det_fin_two]
  norm_num [after]
  decide

theorem different :
    Twice.inputDen before target = 4 ∧ Twice.inputDen after target = 2 ∧
    scale X y 4 1 = 16 ∧ GramScale.common after target 1 = 2 := by decide

theorem rep : GramRebase.Represents X y 4 after target := by
  have h := (GramRebase.original before target).right change
  rw [update, different.1] at h
  exact h

theorem arrays :
    projected X y 1 0 0 = 0 ∧ projected X y 1 1 0 = 16 ∧
    (GramCore.run X y 1).target 0 = 0 ∧ (GramCore.run X y 1).target 1 = 16 := by decide

theorem fits : Bounds (projected X y 1) (GramCore.run X y 1).target rows.get
    (scale X y 4 1) variance 5 5 4 := by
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

theorem numerators :
    let raw := numerator (projected X y 1) (GramCore.run X y 1).target
    raw (rows.get (0 : Fin 4)) = 2304 ∧ raw (rows.get (1 : Fin 4)) = 0 ∧
    raw (rows.get (2 : Fin 4)) = 2304 ∧ raw (rows.get (3 : Fin 4)) = 0 := by decide

/-- Compare to the signed, repeated-ID cutoff test in WeightJoin. -/
theorem reference :
    ReverseRAM.seriesTable (k := 1) after target rows pos variance 1 = WeightJoin.Boundary.table := by
  have scores : RationalReader.score (k := 1) after target rows.get = WeightJoin.Boundary.values := by
    rw [← values (at_cut rep rank (by decide : 1 ≤ 15*0+2))]
    funext i
    change Fin 4 at i
    fin_cases i <;> decide
  rw [ReverseRAM.seriesTable, scores, WeightJoin.Boundary.reference]
  rfl

#print axioms before
#print axioms after
#print axioms change
#print axioms X
#print axioms y
#print axioms update
#print axioms rank
#print axioms different
#print axioms rep
#print axioms arrays
#print axioms fits
#print axioms numerators
#print axioms reference

end CVPRelease.ScaledWeights.Boundary
