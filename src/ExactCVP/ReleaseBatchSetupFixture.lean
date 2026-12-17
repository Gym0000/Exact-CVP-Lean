import ExactCVP.ReleaseBatchSetupBounds

/-! Fixtures with arbitrary prior words in every unused register. -/
namespace CVPRelease.BatchSetup.Boundary

open LinftySVP.Algorithm (Memory State init)
open MatVec (Mat)
open Spec (Basis)
open QueryRAM.Boundary (left)
open scoped Matrix

/-- Truncate only at the clean frontier. -/
noncomputable def bank (free : ℕ) (old : ℕ → ℤ) : Memory :=
  Finsupp.onFinset (Finset.range free) (fun i => if i < free then old i else 0)
    (by intro i hi; rw [Finset.mem_range]; by_contra h; simp [h] at hi)

noncomputable def single (old : ℕ → ℤ) : State :=
  let z := (((bank 259 old).update 230 1).update 231 1).update 232 258
  let y := (((z.update 235 1).update 239 259).update 240 1).update 258 1
  init y

theorem single_entry (old : ℕ → ℤ) :
    Entry 258 259 1 1 (1 : Mat 1 1) (1 : Basis 1 1) (single old).mem := by
  refine ⟨?_, by decide, by decide, le_rfl, Issued.Boundary.full, by decide,
    le_rfl, ?_, by decide, ?_, ?_⟩
  · constructor <;> simp [single, init, FasterSVP.RAM.init, Finsupp.update_apply]
  · intro i j
    fin_cases i
    fin_cases j
    simp [single, init, FasterSVP.RAM.init, Finsupp.update_apply]
  · intro i j
    simp [Matrix.one_apply]
  · intro i hi
    simp only [single, init, FasterSVP.RAM.init]
    repeat rw [Finsupp.update_apply, ite_eq_right (by omega)]
    simp [bank, show ¬i < 259 by omega]

/-- The first two rows are independent. The third row exercises the
normalization of a pair of zeros. -/
def Q : Basis 3 2 := QueryRAM.rational left 6

theorem full : LinearIndependent ℚ Q.col := by
  rw [Fintype.linearIndependent_iff]
  intro c rel i
  have row0 := congrFun rel (0 : Fin 3)
  have row1 := congrFun rel (1 : Fin 3)
  norm_num [Fin.sum_univ_two, Q, Matrix.col, QueryRAM.rational, left] at row0 row1
  fin_cases i <;> simp <;> linarith

theorem normalized : Spec.basisFields Q = [3,2,-1,2,1,1,2,3,-1,3,0,1,0,1] := by
  decide +kernel

/-- Nonzero initial PC and time. Words 258, 259 and 266 are arbitrary high data. -/
noncomputable def rectangular (old : ℕ → ℤ) : State :=
  let z := (((bank 267 old).update 230 3).update 231 2).update 232 260
  let y := ((z.update 235 6).update 239 267).update 240 5
  let u := ((y.update 260 (-3)).update 261 6).update 262 4
  let v := ((u.update 263 (-2)).update 264 0).update 265 0
  { init v with pc := 3, time := 41 }

theorem rectangular_entry (old : ℕ → ℤ) : Entry 260 267 5 6 left Q (rectangular old).mem := by
  refine ⟨?_, by decide, by decide, by decide, full, by decide, by decide,
    ?_, by decide, QueryRAM.rational_rep left (by decide), ?_⟩
  · constructor <;> simp [rectangular, init, FasterSVP.RAM.init, Finsupp.update_apply]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [rectangular, init, FasterSVP.RAM.init, Finsupp.update_apply, left]
  · intro i hi
    simp only [rectangular, init, FasterSVP.RAM.init]
    repeat rw [Finsupp.update_apply, ite_eq_right (by omega)]
    simp [bank, show ¬i < 267 by omega]

theorem prior (old : ℕ → ℤ) (i : ℕ)
    (hi : i = 258 ∨ i = 259 ∨ i = 266 ∨ 241 ≤ i ∧ i ≤ 255 ∨ i < 230) :
    (rectangular old).mem i = old i := by
  simp only [rectangular, init, FasterSVP.RAM.init]
  repeat rw [Finsupp.update_apply, ite_eq_right (by omega)]
  simp [bank, show i < 267 by omega]

#print axioms single_entry
#print axioms full
#print axioms normalized
#print axioms rectangular_entry
#print axioms prior

end CVPRelease.BatchSetup.Boundary
