import ExactCVP.ReleaseShearRAMPolynomial

/-! # Physical boundary tests on arbitrary, possibly dirty, entry memory -/

namespace CVPRelease.ShearRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

/-- The first column is masked. The other two raw dots are -8 and 0.
A row scan in place of a column scan would give different answers.
All data segments are adjacent and the output ends at the window limit. -/
theorem signed_cancellation (dirty : Memory) :
    let d := (((((dirty.update 210 3).update 211 0).update 212 258).update 213 261).update
      214 262).update 215 271
    let l := (((d.update 258 2).update 259 (-3)).update 260 4).update 261 (-9)
    let a := (((l.update 262 3).update 263 (-1)).update 264 2)
    let b := (((a.update 265 0).update 266 2).update 267 0)
    let m := (((b.update 268 0).update 269 0).update 270 (-1))
    let W := window ⟨258,261,262,271⟩ 3 4 1
    W.hi = 279 ∧ W.width = 12 ∧
    Runs W text m 852 (writes 271 3) (fun u =>
      WordsAt u 271 [-3,2,0,1,-4,3,0,1] ∧ u 270 = -1 ∧ u 279 = dirty 279 ∧
      u 225 = dirty 225 ∧ u 250 = dirty 250) := by
  intro d l a b m W
  let p : Pointers := ⟨258,261,262,271⟩
  let x : Row 3 := ⟨0,![2,-3,4],-9,!![3,-1,2; 0,2,0; 0,0,-1]⟩
  have sep : Separated p 3 1 := by constructor <;> first | decide | unfold apart; decide
  have fits : Fits x 4 := by
    constructor
    · intro i; fin_cases i <;> decide
    · decide
    · intro i j; fin_cases i <;> fin_cases j <;> decide
    · decide
  have line : vw x.L = [2,-3,4] := by decide
  have mat : zm x.T = [3,-1,2,0,2,0,0,0,-1] := by decide
  have input : Input p x m := by
    refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
    all_goals simp [p,line,mat,wordsAt_cons,m,b,a,l,d,Finsupp.update_apply,show x.i.val = 0 by rfl,
      show x.b = -9 by rfl]
  have answer : x.words = [-3,2,0,1,-4,3,0,1] := by decide
  have result := runs (W := W) ⟨sep.single 4,fits,le_rfl⟩ input
  rw [answer] at result
  refine ⟨rfl,rfl,result.result fun _ fr h => ⟨h,?_,?_,?_,?_⟩⟩
  all_goals
    rw [fr _ (by simp [writes,p,rowLen])]
    simp [m,b,a,l,d,Finsupp.update_apply]

/-- One row, no later coordinate. Even a negative diagonal in each
input is legal when the diagonal product is positive. -/
theorem singleton (dirty : Memory) :
    let d := (((((dirty.update 210 1).update 211 0).update 212 262).update 213 263).update
      214 264).update 215 258
    let m := ((d.update 262 (-2)).update 263 0).update 264 (-3)
    Runs (window ⟨262,263,264,258⟩ 1 2 1) text m 246 (writes 258 1)
      (fun u => WordsAt u 258 [0,1,0,1] ∧ u 257 = dirty 257 ∧ u 262 = -2) := by
  intro d m
  let p : Pointers := ⟨262,263,264,258⟩
  let x : Row 1 := ⟨0,fun _ => -2,0,fun _ _ => -3⟩
  have sep : Separated p 1 1 := by constructor <;> first | decide | unfold apart; decide
  have h : Input p x m := by
    refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
    all_goals simp [m,d,p,x,vw,zm,List.ofFn_succ,wordsAt_cons,Finsupp.update_apply]
  have fit : Fits x 2 := ⟨fun _ => show bits (-2) ≤ 2 by decide, by decide,
    fun _ _ => show bits (-3) ≤ 2 by decide,by decide⟩
  have ans : x.words = [0,1,0,1] := by decide
  have proof := runs (W := window p 1 2 1) ⟨sep.single 2,fit,le_rfl⟩ h
  rw [ans] at proof
  refine proof.result fun _ fr words => ⟨words,?_,?_⟩
  all_goals rw [fr _ (by simp [writes,p,rowLen])]; simp [m,d,Finsupp.update_apply]

#print axioms signed_cancellation
#print axioms singleton
end CVPRelease.ShearRAM
