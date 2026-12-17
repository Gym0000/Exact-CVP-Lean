import ExactCVP.ReleaseRepresentBoundary

/-! # A signed example at scale six with collisions, ties and strict improvements -/

namespace CVPRelease.Represent.Test

open LinftySVP.Algorithm renaming bits → bitCount
open Split (IntTable)

def basis : Spec.Basis 1 2 := Matrix.of ![![(-1/2 : ℚ),1]]
def target : Fin 1 → ℚ := ![-1/2]
def X : IntTable 1 2 := ![![-3,6]]
def V : Fin 1 → ℤ := ![-3]

def rows : List (Spec.Coeff 2) :=
  [![5,0], ![-2,0], ![-1,0], ![4,0], ![1,-1], ![3,0], ![1,-1], ![-2,0]]

def distances : Fin 8 → ℤ := ![144,81,36,81,36,36,36,81]
def offsets : Fin 8 → ℕ := ![1,0,1,0,3,1,3,0]
def expected : List (Spec.Coeff 2) := [![-1,0], ![1,-1], ![-2,0]]

theorem scale : Scaled basis target 6 X V := by
  refine ⟨by decide, ?_, ?_⟩
  · intro i j
    fin_cases i
    fin_cases j <;> norm_num [basis, X]
  · intro i
    fin_cases i
    norm_num [target, V]

theorem noncanonical : (CVPBase.Distance.denominator basis target : ℤ) ≠ 6 := by
  norm_num [CVPBase.Distance.denominator, basis, target, Fin.prod_univ_two]

theorem fit : Fits 3 X V rows := by
  constructor
  · change ∀ i j, bitCount (X i j) ≤ 3
    decide
  · change ∀ i, bitCount (V i) ≤ 3
    decide
  · intro i j
    change Fin 8 at i
    fin_cases i <;> fin_cases j <;> decide

theorem values : ScoreRAM.scores X V rows.get = distances := by
  funext i
  change Fin 8 at i
  fin_cases i <;> norm_num [ScoreRAM.scores, ScoreRAM.score, ScoreRAM.square, ScoreRAM.dot,
    Fin.sum_univ_two, X, V, distances] <;> decide

theorem keys : ParityKeys.keys rows = offsets := by
  funext i
  change Fin 8 at i
  fin_cases i <;> decide

/-- The odd first row loses on a strict improvement. IDs 2 and 5
tie, as do IDs 1, 3 and 7. IDs 4 and 6 carry identical rows. -/
theorem pairs : CleanList.selectIds basis target rows = [(5,2),(6,4),(7,1)] := by
  rw [← scale.pairs rows, keys, values]
  decide

theorem kept : ids X V rows = ([2,4,1] : List (Fin 8)) := by
  rw [ids, keys, values]
  change Winners.ids offsets distances = ([2,4,1] : List (Fin 8))
  decide

theorem representatives : CleanList.representatives basis target rows = expected := by
  rw [← scale.gather rows, kept]
  rfl

#print axioms scale
#print axioms noncanonical
#print axioms fit
#print axioms values
#print axioms keys
#print axioms pairs
#print axioms kept
#print axioms representatives

end CVPRelease.Represent.Test
