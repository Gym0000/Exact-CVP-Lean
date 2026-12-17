import ExactCVP.ReleaseBasisGridRect

/-! # Regression for a basis change that changes both grid and denominator -/

namespace CVPRelease.BasisGrid.Boundary.Changed

open LinftySVP.Algorithm (Memory)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagLayout (Bases Layout)
open CVP.Parameters (Schedule)
open scoped Matrix

def buf : Bases := ⟨320,326,330⟩
def original : Spec.Basis 2 2 := !![-1/2,9/2; 1,-8]
def current : Spec.Basis 2 2 := !![-1/2,0; 1,1]
def shear : Tiny.Change 2 := !![1,9; 0,1]
def old : GramCore.Data 2 2 := ![![-2,4], ![18,-32]]
def cols : GramCore.Data 2 2 := ![![-2,4], ![0,4]]

/-- An integral unimodular right action. The old second column has six
magnitude bits. Only the current data need to fit the new three-bit bound. -/
theorem update :
    shear.det = 1 ∧ GramRebase.multiply old shear = cols ∧
    original * shear.map (Int.castRingHom ℚ) = current := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [shear, Matrix.det_fin_two]
  · funext j i
    fin_cases j <;> fin_cases i <;> decide +kernel
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [current, original, shear, Matrix.mul_apply, Fin.sum_univ_two]

theorem represents : GramRebase.Represents cols 0 4 current 0 := by
  have init : GramRebase.Represents old 0 4 original 0 := by
    refine ⟨by decide, ?_, ?_⟩
    · intro j
      funext i
      rw [GramCore.basis_col, GramCore.cast_eq, Pi.smul_apply, smul_eq_mul]
      fin_cases j <;> fin_cases i <;> decide +kernel
    · funext i
      simp [GramCore.cast_eq]
  have h := init.right shear
  rwa [update.2.1, update.2.2] at h

theorem sizes :
    Twice.inputDen original 0 = 4 ∧ Twice.inputDen current 0 = 2 ∧
    Grid.entryBits original = 4 ∧ Grid.entryBits current = 2 ∧
    (GridSolve.widths original).length = 133 ∧ (GridSolve.widths current).length = 93 := by
  have first : Grid.entryBits original = 4 := by decide +kernel
  have next : Grid.entryBits current = 2 := by decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, first, next, ?_, ?_⟩
  · rw [GridSolve.widths, List.length_map, Grid.squares_length, Grid.matrixGrid_length, first]
  · rw [GridSolve.widths, List.length_map, Grid.squares_length, Grid.matrixGrid_length, next]

theorem full : LinearIndependent ℚ current.col := by
  apply Matrix.linearIndependent_cols_of_det_ne_zero
  norm_num [current, Matrix.det_fin_two]

/-- The packed columns, zero target and accumulated shear occupy consecutive
intervals. All other incoming words below 330 can be arbitrarily large. -/
noncomputable def entry (c : Schedule) (s : Memory) : Memory :=
  let v := s.filter (· < 330)
  let x := (((v.update 320 (-2)).update 321 4).update 322 0).update 323 4
  let y := (x.update 324 0).update 325 0
  let u := (((y.update 326 1).update 327 9).update 328 0).update 329 1
  flag c buf 2 2 4 u

theorem packed (c : Schedule) (s : Memory) :
    GramRAM.Packed (entry c s) buf.cols cols 0 ∧ Edge.TableAt (entry c s) buf.change shear := by
  rw [GramRAM.packed_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j
    rw [entry, flag_high _ _ _ _ _ _ _ (by dsimp [buf]; omega)]
    fin_cases i <;> fin_cases j <;> simp [cols, buf, Finsupp.update_apply]
  · intro j
    rw [entry, flag_high _ _ _ _ _ _ _ (by dsimp [buf]; omega)]
    fin_cases j <;> simp [buf, Finsupp.update_apply]
  · intro i j
    rw [entry, flag_high _ _ _ _ _ _ _ (by dsimp [buf]; omega)]
    fin_cases i <;> fin_cases j <;> simp [shear, buf, Finsupp.update_apply]

theorem start (c : Schedule) (s : Memory) :
    Start c 1 buf cols 0 4 current 0 3 (entry c s) := by
  refine ⟨flag_header .., by constructor <;> decide, (packed c s).1, ?_,
    represents, full, by decide, ?_, by decide⟩
  · intro i hi
    change 330 ≤ i at hi
    rw [entry, flag_high _ _ _ _ _ _ _ (by omega)]
    simp (disch := omega) only [Finsupp.update_apply, Finsupp.filter_apply, ite_eq_right]
  · constructor
    · intro j i
      fin_cases j <;> fin_cases i <;> decide
    · intro i
      exact Nat.zero_le _

/-- Read the result through its paid descriptors. In particular the packed
and transposed arrays have distinct middle words. The old 133-pair list
would cross the actual free pointer. -/
theorem current_grid (c : Schedule) (s : Memory) :
    Runs (window buf 2 2 3) text (entry c s) (ticks 2 2 3) (writes buf 2 2 2) (fun z =>
      WordsAt z 320 [-2,4,0,4,0,0] ∧ Edge.TableAt z 326 shear ∧
      z 232 = 336 ∧ WordsAt z 336 [-2,0,4,4] ∧
      z 233 = 351 ∧ WordsAt z 351 [1,0,0,1] ∧
      z 234 = 365 ∧ WordsAt z 365 [2,2,-1,2,0,1,1,1,1,1] ∧ z 235 = 4 ∧
      z 236 = 375 ∧ z 237 = 93 ∧ z 238 = 2 ∧ z 239 = 561 ∧ Guest.Clean 561 z ∧
      readBasis z 2 2 = current ∧ readGrid z = GridSolve.widths current ∧
      readGrid z ≠ GridSolve.widths original ∧ z 247 = 2 ∧ z 248 = 0) := by
  have h := start c s
  have call := runs h
  obtain ⟨_, _, _, g, oldLen, newLen⟩ := sizes
  rw [g] at call
  apply call.result
  intro z _ out
  have data : WordsAt z 320 [-2,4,0,4,0,0] := by
    simp only [wordsAt_cons, wordsAt_nil, and_true]
    exact ⟨out.packed.col 0 0, out.packed.col 0 1, out.packed.col 1 0, out.packed.col 1 1,
      out.packed.target 0, out.packed.target 1⟩
  obtain ⟨_, left, right⟩ := QueryRAM.input_iff.mp out.input
  have fields := out.canonical.fields
  rw [show Spec.rows (rows cols) = [-2,0,4,4] by decide +kernel] at left
  rw [show Spec.rows (1 : MatVec.Mat 2 2) = [1,0,0,1] by decide +kernel] at right
  rw [show Spec.basisFields current = [2,2,-1,2,0,1,1,1,1,1] by decide +kernel] at fields
  have profile := out.profile
  have clean := out.clean
  rw [g] at profile clean
  refine ⟨data, out.change h.layout shear (packed c s).2, out.input.args.left, left,
    out.input.args.right, right, out.input.args.dest, fields, out.input.args.denom,
    profile.base, profile.count, profile.measured, profile.next, clean, out.readback.2.1,
    out.decode, ?_, out.header.index, out.header.left⟩
  intro eq
  rw [out.decode] at eq
  have := congrArg List.length eq
  omega

#print axioms update
#print axioms represents
#print axioms sizes
#print axioms full
#print axioms packed
#print axioms start
#print axioms current_grid

end CVPRelease.BasisGrid.Boundary.Changed
