import ExactCVP.ReleaseTinyScanBoundary

/-! # A signed rank-two example with a radix carry -/

namespace CVPRelease.TinyScan

open LinftySVP.Algorithm (Memory bits Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table Vec digits solve)
open Tiny (leafCount)
open ScoreRAM (Traced)
open Edge (RowAt TableAt ExactRun Observed Log)


namespace Test
open CVPBase

def pairPorts : Ports := ⟨258,262,264⟩
def pairMatrix : Table 2 := ![![2,-3],![0,2]]
def pairTarget : Vec 2 := ![-3,-3]
noncomputable def basis : Spec.Basis 2 2 := !![2, -3; 0, 2]
noncomputable def point : Fin 2 → ℚ := ![-3,-3]

theorem pair_sep : Separate pairPorts 2 := ⟨by decide,by decide,by decide,by decide⟩
theorem pair_fit : Fits 2 pairMatrix pairTarget := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i
    fin_cases i <;> decide

theorem orthogonal : rationalGS basis = ![![2,0], ![0,2]] := by
  have e : Finset.Iio (1 : Fin 2) = {0} := by decide
  have z : Finset.Iio (0 : Fin 2) = ∅ := by decide
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rationalGS, gsTable, orthogonalResidual, dotComponent, dotProduct,
      Fin.sum_univ_two, basis, Matrix.col, e, z, Function.update_apply]

theorem pair_cache : Backsolve.Target pairMatrix pairTarget basis point := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i <;> decide
  · intro i j
    simp only [gsCoeff, gsCoordinate, gsLengthSq, orthogonal]
    fin_cases i <;> fin_cases j <;>
      norm_num [pairMatrix, basis,
        dotProduct, Fin.sum_univ_two, Matrix.col]
  · intro i
    fin_cases i <;>
      norm_num [gsCoordinate, gsLengthSq, orthogonal, pairMatrix, pairTarget, point,
        dotProduct, Fin.sum_univ_two]

noncomputable def pairEntry (m : Memory) : Memory :=
  let cached := (((m.update 258 2).update 259 (-3)).update 260 0).update 261 2
  header ((cached.update 262 (-3)).update 263 (-3)) pairPorts 2

theorem pair_input (m : Memory) : Input pairPorts pairMatrix pairTarget (pairEntry m) := by
  refine ⟨header_args .., ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pairEntry, pairPorts, header, Finsupp.update_apply, pairMatrix]
  · intro i
    fin_cases i <;> norm_num [pairEntry, pairPorts, header, Finsupp.update_apply, pairTarget]

/-- Adjacent rows 2 and 3 cross a radix boundary. Both entries of both
rows, and the first and last rows, are checked at their absolute addresses. -/
theorem carry (m : Memory) :
    Runs (machineWindow pairPorts 2 2) text (pairEntry m) 1578 (writes pairPorts 2) (fun u =>
      readRows u 2 = (Tiny.explore basis point (Tiny.table basis) 2 (fun _ => 0)).leaves ∧
      u 214 = 266 ∧ u 215 = 9 ∧ u 216 = 284 ∧
      u 266 = -5 ∧ u 267 = -2 ∧ u 270 = -3 ∧ u 271 = -2 ∧
      u 272 = -4 ∧ u 273 = -1 ∧ u 282 = 0 ∧ u 283 = 0) := by
  obtain ⟨u, path, out⟩ := exact_run (concrete pair_sep 2) (pair_input m) pair_fit (wide_enough ..)
  exact path.runs ⟨out.leaves pair_cache, out.table.args.coeff, out.table.args.count,
    out.table.args.dest,
    (out.values ⟨0,by decide⟩ 0).trans (by decide), (out.values ⟨0,by decide⟩ 1).trans (by decide),
    (out.values ⟨2,by decide⟩ 0).trans (by decide), (out.values ⟨2,by decide⟩ 1).trans (by decide),
    (out.values ⟨3,by decide⟩ 0).trans (by decide), (out.values ⟨3,by decide⟩ 1).trans (by decide),
    (out.values ⟨8,by decide⟩ 0).trans (by decide), (out.values ⟨8,by decide⟩ 1).trans (by decide)⟩

#print axioms pair_cache
#print axioms carry
end Test

end CVPRelease.TinyScan
