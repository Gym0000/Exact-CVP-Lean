import ExactCVP.ReleasePivotUseBoundary

/-!
# Relocated singleton, rational scaling and empty rectangle tests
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
open LinftySVP.Algorithm renaming State → RamState, Program → Prog, run → ramRun
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

namespace Boundary

noncomputable def basis : Spec.Basis 1 1 := fun _ _ => 3/2
noncomputable def target : Fin 1 → ℚ := fun _ => 0
def first : Fin 1 := ⟨0,by decide⟩
def single : Fin (1-first.val) → ℤ := fun _ => -6

noncomputable def fixture (s : Mem) : Mem :=
  let a := (((s.update 50 1).update 51 265).update 52 266).update 53 264
  let b := (((a.update 258 3).update 259 2).update 260 0).update 261 1
  let c := ((b.update 200 1).update 201 0).update 202 267
  let d := ((c.update 203 1).update 204 262).update 205 268
  (((d.update 210 2).update 211 258).update 212 262).update 264 (-6)

theorem sample (s : Mem) :
    Args 262 267 268 1 first (fixture s) ∧ DenomRAM.Args 258 262 2 (fixture s) ∧
    WordsAt (fixture s) 258 ((Input.fields basis target).drop 2) ∧
    (fixture s) 50 = 1 ∧ (fixture s) 51 = 265 ∧ (fixture s) 52 = 266 ∧
    (fixture s) 53 = 264 ∧ ∀ j : Fin (1-first.val), (fixture s) (264+j.val) = single j := by
  have data : (Input.fields basis target).drop 2 = [3,2,0,1] := by decide +kernel
  rw [data]
  refine ⟨⟨⟨?_,?_,?_⟩,?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  all_goals try intro j; fin_cases j
  all_goals simp [fixture,first,single,Finsupp.update_apply]

theorem negative : single ≠ 0 := by
  intro e
  have h := congrFun e ⟨0,by decide⟩
  exact (by decide : (-6 : ℤ) ≠ 0) h

theorem singleton_output {u : Mem} (post : Result 262 267 268 basis target first single u) :
    u 220 = 2 ∧ u 262 = 3 ∧ u 267 = -1 ∧ u 268 = -3 := by
  have a : cleared basis target 0 0 = 3 := by decide +kernel
  have b : FlagStep.block first (pivot single) 0 0 = -1 := by decide +kernel
  have c : (cleared basis target * FlagStep.block first (pivot single)) 0 0 = -3 := by
    rw [Matrix.mul_apply,Fin.sum_univ_one,a,b]
    decide
  exact ⟨post.den.trans (by decide +kernel),(post.out.product.factors.left 0 0).trans a,
    (post.out.product.factors.right 0 0).trans b,(post.out.product.stored 0 0).trans c⟩

/-- Entire placed execution on the single negative pivot at PC 17.
No output word, work register or incoming clock is set by the test. -/
theorem relocated (s : Mem) (time peak : ℕ) (rest : Prog) :
    let P := List.replicate 17 (.halt : LinftySVP.Algorithm.Instr) ++
      (fragment ctl (lowered fullText) 17 ++ rest)
    let x : RamState := ⟨17, fixture s, false, time, peak⟩
    ∃ y k, ramRun P k x = PMF.pure y ∧ y.pc = 17 + (lowered fullText).size ∧
      y.halted = false ∧ y.mem 220 = 2 ∧ y.mem 262 = 3 ∧ y.mem 267 = -1 ∧ y.mem 268 = -3 ∧
      y.mem 269 = s 269 ∧ ∀ j, ramRun P (k+j) x = ramRun P j y := by
  intro P x
  obtain ⟨args,desc,fields,rank,vector,matrix,ptr,coeff⟩ := sample s
  have here : At P 17 (fragment ctl (lowered fullText) 17) := (At.self P).right.left
  obtain ⟨y,k,out,_,_⟩ := Packed.release (x := x) negative rfl here fields desc args
    rank vector matrix ptr coeff
  obtain ⟨den,left,block,product⟩ := singleton_output out.placed.result
  refine ⟨y,k,out.actual,out.placed.pc,out.placed.live,den,left,block,product,
    (out.placed.frame 269 ?_).trans ?_,?_⟩
  · simp [fullWrites,DenomRAM.mem_writes,Pivot.Scan.footprint,Pivot.Scan.area,
      LinftySVP.Layered.Main.Impl.ReduceBasis.Completion.writes,applyWrites,area,
      show ctl = 256 from rfl,Packed.c5,Packed.vec,Packed.mat,Packed.src,Packed.rect,Packed.square,
      Packed.dst,show active single = 1 by decide +kernel]
  · simp [x,fixture,Finsupp.update_apply]
  · intro j
    rw [LinftySVP.Algorithm.run_add,out.actual,PMF.pure_bind]

/-- No row means no store even when the input and output pointers coincide. -/
theorem empty {W : Window} {s : Mem} {p d n w b : ℕ}
    {X : Matrix (Fin 0) (Fin n) ℤ} {C : Matrix (Fin n) (Fin n) ℤ}
    (lay : MulLayout W d p d 0 n) (h : Factors d p d X C s) (hc : FitsTable b C)
    (wide : productWidth n w b ≤ (W.env 0).width) :
    Runs W mulText s 7 (area d 0 n)
      (fun u => Multiplied d p d w b X C u ∧ ∀ a ≥ 257, u a = s a) := by
  have hx : FitsTable w X := fun i => Fin.elim0 i
  rw [← show mulTicks 0 n = 7 by rw [mul_ticks]; simp]
  apply (mul_run lay h hx hc wide).result
  intro u fr post
  refine ⟨post,fun a ha => fr a ?_⟩
  simp [area,show ctl = 256 from rfl]
  omega

#print axioms relocated
#print axioms empty
end Boundary
end CVPRelease.PivotUse
