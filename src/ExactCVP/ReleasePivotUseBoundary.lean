import ExactCVP.ReleasePivotUseCost

/-!
# Boundary executions with arbitrary prior contents
-/

namespace CVPRelease.PivotUse

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (addr Stored)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
local notation "widthOf" => LinftySVP.Algorithm.bits
local notation "Mem" => LinftySVP.Algorithm.Memory
open Edge (FitsTable TableAt)

open LinftySVP.Layered.Main.Impl.ReduceBasis.Completion (Layout Ports magnitude requiredWidth)
open Pivot (active input pivot readPivot)

namespace Boundary

def win : Window := ⟨258,309,32,by decide⟩
def cut : Fin 5 := ⟨1,by decide⟩
def z : Fin (5-cut.val) → ℤ := ![2,3,-1,0]

theorem nonzero : z ≠ 0 := fun e => (by decide : z ⟨0,by decide⟩ ≠ 0) (congrFun e ⟨0,by decide⟩)
theorem cutoff : active z = 3 := by decide +kernel

def buffers : Layout win (active z) := ⟨262,265,by decide,by decide +kernel,
  by rw [cutoff]; decide⟩

def X : Matrix (Fin 1) (Fin 5) ℤ := fun _ => ![7,-2,5,4,-3]
def expected : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![1,0,0,0,0], ![0,2,1,0,0], ![0,3,0,1,0], ![0,-1,0,0,0], ![0,0,0,0,1]]

theorem block_eq : FlagStep.block cut (pivot z) = expected := by
  ext r j
  fin_cases r <;> fin_cases j <;> decide +kernel

theorem product_eq : X * FlagStep.block cut (pivot z) =
    (fun _ => ![7,7,-2,5,-3] : Matrix (Fin 1) (Fin 5) ℤ) := by
  rw [block_eq]
  ext r j
  rw [Matrix.mul_apply]
  fin_cases j <;> norm_num [Fin.sum_univ_succ,X,expected]

theorem layout : SourceLayout buffers 299 274 304 1 5 := by
  refine ⟨⟨⟨by decide,by decide,Or.inl ?_,Or.inl ?_⟩,
    ⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide,by decide,
     Or.inl (by decide),Or.inl (by decide)⟩,Or.inr (by decide)⟩,Or.inr ?_,Or.inr ?_⟩
  all_goals decide +kernel

/-- Input touches neither the block nor the product. -/
noncomputable def entry (s : Mem) : Mem :=
  let a := (((s.update 50 4).update 51 262).update 52 265).update 53 258
  let b := (((a.update 258 2).update 259 3).update 260 (-1)).update 261 0
  let c := ((b.update 200 5).update 201 1).update 202 274
  let d := ((c.update 203 1).update 204 299).update 205 304
  ((((d.update 299 7).update 300 (-2)).update 301 5).update 302 4).update 303 (-3)

theorem data (s : Mem) :
    Args 299 274 304 1 cut (entry s) ∧ Pivot.Scan.Loaded buffers 258 (entry s) ∧
    TableAt (entry s) 299 X := by
  refine ⟨⟨⟨?_,?_,?_⟩,?_,?_,?_⟩,⟨by decide,by decide,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals try first | (intro r j; fin_cases r; fin_cases j) | (intro j; fin_cases j)
  all_goals norm_num [entry,cut,z,X,buffers,Finsupp.update_apply]
  all_goals rfl

/-- Reversed rows, column zero fixed, columns one and two exchanged.
Both outer identity coordinates survive and the last store region ends at hi. -/
theorem signed_rectangle (s : Mem) :
    Runs win fromSourceText (entry s) (scanTicks z + applyTicks 1 5)
      (Pivot.Scan.footprint buffers.vec buffers.mat (active z) ∪ applyWrites 274 304 1 5)
      (fun u => Stored u 274 expected ∧ u 304 = 7 ∧ u 305 = 7 ∧ u 306 = -2 ∧
        u 307 = 5 ∧ u 308 = -3 ∧ u 257 = s 257 ∧ u 309 = s 309) := by
  obtain ⟨args,load,table⟩ := data s
  have small : FitsTable 3 X := by intro r j; fin_cases r; fin_cases j <;> decide
  have scale : Scaled 1 (X.map (Int.castRingHom ℚ)) X := by
    intro r j
    simp
  have wide : totalWidth 5 3 z ≤ (win.env 0).width := by decide +kernel
  apply (from_source layout args load nonzero table small scale wide).result
  intro u fr result
  have block := result.product.factors.right
  have product := result.product.stored
  rw [block_eq] at block
  rw [product_eq] at product
  refine ⟨block, product 0 0, product 0 1, product 0 2, product 0 3, product 0 4,
    (fr 257 (by decide +kernel)).trans ?_, (fr 309 (by decide +kernel)).trans ?_⟩
  all_goals simp [entry,Finsupp.update_apply]

#print axioms signed_rectangle
end Boundary
end CVPRelease.PivotUse
