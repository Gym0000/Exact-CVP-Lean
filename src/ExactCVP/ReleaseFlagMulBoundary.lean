import ExactCVP.ReleaseFlagMulCost

/-!
# Signed rectangular execution

The two square matrices do not commute. Both have distinct off-diagonal
entries. The two basis columns contain three coordinates apiece, so an
incorrect stride, transpose, or multiplication order changes the readout.
-/

namespace CVPRelease.FlagMul

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (addr Stored)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Data Column)
open Edge (FitsTable TableAt RowAt)
open PivotUse
local notation "Mem" => LinftySVP.Algorithm.Memory
local notation "widthOf" => LinftySVP.Algorithm.bits

namespace Boundary

def X : Data 3 2 := ![![2,-3,5],![-7,11,13]]
def y : Column 3 := ![-17,0,19]
def U : Tiny.Change 2 := ![![2,-1],![-3,2]]
def V : Tiny.Change 2 := ![![1,2],![-2,-3]]

def columns : Data 3 2 := ![![16,-25,-21],![25,-39,-29]]
def product : Tiny.Change 2 := ![![4,7],![-7,-12]]

theorem columns_eq : GramRebase.multiply X V = columns := by
  funext j r
  fin_cases j <;> fin_cases r <;> decide +kernel

theorem product_eq : U * V = product := by
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem orientation :
    GramRebase.multiply X V ≠ GramRebase.multiply X V.transpose ∧ U * V ≠ V * U := by
  constructor
  · intro eq
    have bad := congrFun (congrFun eq 0) 0
    exact (by decide +kernel : GramRebase.multiply X V 0 0 ≠
      GramRebase.multiply X V.transpose 0 0) bad
  · intro eq
    have bad := congrArg (fun A : Tiny.Change 2 => A 0 0) eq
    change (U * V) 0 0 = (V * U) 0 0 at bad
    rw [Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_two] at bad
    norm_num [U,V] at bad

/-- Only entry words are initialized. The first output is adjacent to V. -/
noncomputable def entry (s : Mem) : Mem :=
  let h := (((s.update 210 3).update 211 2).update 212 258).update 213 267
  let p := (h.update 214 271).update 215 275
  let c := ((p.update 258 2).update 259 (-3)).update 260 5
  let e := ((c.update 261 (-7)).update 262 11).update 263 13
  let t := ((e.update 264 (-17)).update 265 0).update 266 19
  let left := (((t.update 267 2).update 268 (-1)).update 269 (-3)).update 270 2
  (((left.update 271 1).update 272 2).update 273 (-2)).update 274 (-3)

theorem layout : Layout 258 267 271 275 3 2 := by constructor <;> decide

theorem input (s : Mem) : Input 258 267 271 275 X y U V (entry s) := by
  refine ⟨⟨?_,?_,?_,?_,?_,GramRAM.packed_iff.mpr ⟨?_,?_⟩,?_⟩,?_,?_⟩
  all_goals try first | (intro i j; fin_cases i <;> fin_cases j) | (intro i; fin_cases i)
  all_goals norm_num [entry,Finsupp.update_apply,addr,X,y,U,V]

theorem small : GramRAM.Small 5 X y := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i
    fin_cases i <;> decide

theorem prior_width : FitsTable 2 U := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem factor_width : FitsTable 2 V := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

/-- The first pass ends at 284 and has not touched the next allocation. -/
theorem first_pass (s : Mem) :
    Runs (window 275 3 2 5 2 2) basisText (entry s) 329 (basisWrites 275 3 2)
      (fun u => GramRAM.Packed u 275 columns y ∧ u 216 = 284 ∧
        u 217 = s 217 ∧ u 284 = s 284) := by
  have lay := layout.basis (W := window 275 3 2 5 2 2) le_rfl
  have path := basis_run lay (input s).toBasisInput small factor_width (window_width 275 3 2 5 2 2)
  rw [show basisTicks 3 2 = 329 by decide] at path
  apply path.result
  intro u fr result
  have packed := result.packed
  rw [columns_eq] at packed
  refine ⟨packed,result.ptr,(fr 217 ?_).trans ?_,(result.kept.above 284 le_rfl).trans ?_⟩
  · rw [mem_basisWrites]
    decide
  all_goals simp [entry,Finsupp.update_apply]

/-- A dirty destination and arbitrary caller words on both sides of the arrays.
The addresses below enumerate all thirteen new signed cells in physical order. -/
theorem signed_rectangle (s : Mem) :
    Runs (window 275 3 2 5 2 2) text (entry s) 526 (writes 275 3 2)
      (fun u => u 216 = 284 ∧ u 217 = 288 ∧
        u 275 = 16 ∧ u 276 = -25 ∧ u 277 = -21 ∧
        u 278 = 25 ∧ u 279 = -39 ∧ u 280 = -29 ∧
        u 281 = -17 ∧ u 282 = 0 ∧ u 283 = 19 ∧
        u 284 = 4 ∧ u 285 = 7 ∧ u 286 = -7 ∧ u 287 = -12 ∧
        u 240 = s 240 ∧ u 255 = s 255 ∧ u 257 = s 257 ∧ u 274 = -3 ∧ u 288 = s 288) := by
  have path := execute layout (input s) small prior_width factor_width
  rw [show ticks 3 2 = 526 by decide] at path
  apply path.result
  intro u _ result
  have packed := result.packed
  have table := result.stored
  rw [columns_eq] at packed
  rw [product_eq] at table
  have kept := result.kept
  refine ⟨result.ptr,result.next,
    packed.col 0 0,packed.col 0 1,packed.col 0 2,
    packed.col 1 0,packed.col 1 1,packed.col 1 2,
    packed.target 0,packed.target 1,packed.target 2,
    table 0 0,table 0 1,table 1 0,table 1 1,
    (kept.reserved 240 le_rfl (by decide)).trans ?_,
    (kept.reserved 255 (by decide) (by decide)).trans ?_,
    (kept.below 257 le_rfl (by decide)).trans ?_,result.inputs.factor 1 1,
    (kept.above 288 le_rfl).trans ?_⟩
  all_goals simp [entry,Finsupp.update_apply]

#print axioms orientation
#print axioms first_pass
#print axioms signed_rectangle

end Boundary

end CVPRelease.FlagMul

