import ExactCVP.ReleaseShearRAMBoundary

/-! # Empty and full descending cuts -/

namespace CVPRelease.ShearRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

/-- Empty input and output ranges can begin right at the end of the
window. Only setup and the failed loop test execute. -/
theorem empty_batch (dirty : Memory) :
    let m := (((((dirty.update 210 0).update 211 0).update 212 258).update 213 258).update
      214 258).update 215 258
    Runs (window ⟨258,258,258,258⟩ 0 0 0) batchText m 7 (bankSet 84)
      (fun u => u 80 = 0 ∧ u 81 = 258 ∧ ∀ a, 257 ≤ a → u a = dirty a) := by
  intro m
  let p : Pointers := ⟨258,258,258,258⟩
  let C : LevelReuse.Cache 0 := ⟨0,Fin.elim0,Fin.elim0,Fin.elim0⟩
  let T : ZM 0 0 := Fin.elim0
  let hk : 0 ≤ 0 := le_rfl
  have sep : Separated p 0 0 := by constructor <;> first | decide | unfold apart; decide
  have d : BatchInput p C T hk m := by
    constructor <;> simp [m,p,zm,vw,Finsupp.update_apply]
  have b := sep.batch 0
  have init := batch_init b d
  have call : Runs (window p 0 0 0) batchText m 7 (bankSet 84) (BatchInv p C T hk 0) := by
    refine init.seq_same (j := 3) ?_
    intro u _ h
    have loop := Runs.countdown (r := r[80]) (body := batchBody) (ticks := 0)
      (I := BatchInv p C T hk) (E := bankSet 84) b.room (control 84) (Nat.zero_le _) h
      (fun _ _ v => v.count) (fun _ _ v => v.transfer b) (fun _ _ no => (Nat.not_lt_zero _ no).elim)
    simpa using loop
  apply call.result
  intro u fr out
  refine ⟨out.count,by simpa [frontier,p] using out.ptr,fun a hi => ?_⟩
  rw [fr a (by rw [mem_bankSet]; omega)]
  have ne : ∀ {r : ℕ}, r ≤ 215 → a ≠ r := by intro r hr; omega
  simp (disch := decide) [m,Finsupp.update_apply,ne]

/-- The two selected rows have unequal offsets. The first emitted row
is coordinate 1 with no active coefficients. The next row must retain
its final 1/3, obtained by summing -4 and 6 over a divisor of 6.
The output precedes and abuts the cache. -/
theorem descending_pair (dirty : Memory) :
    let d := (((((dirty.update 210 2).update 211 2).update 212 270).update 213 274).update
      214 276).update 215 258
    let c := (((d.update 270 (-2)).update 271 3).update 272 17).update 273 4
    let b := (c.update 274 15).update 275 24
    let m := (((b.update 276 (-3)).update 277 2).update 278 0).update 279 2
    let W := window ⟨270,274,276,258⟩ 2 5 2
    W.hi = 280 ∧ W.width = 13 ∧
    Runs W batchText m 1307 (batchWrites 258 2 2) (fun u =>
      WordsAt u 258 [3,1,0,1,0,1,5,2,0,1,1,3] ∧ u 270 = -2 ∧ u 280 = dirty 280 ∧
        u 215 = 258) := by
  intro d c b m W
  let p : Pointers := ⟨270,274,276,258⟩
  let C : LevelReuse.Cache 2 := ⟨0,fun _ => 0,!![-2,3;17,4],![15,24]⟩
  let T : ZM 2 2 := !![-3,2;0,2]
  let hk : 2 ≤ 2 := le_rfl
  have sep : Separated p 2 2 := by constructor <;> first | decide | unfold apart; decide
  have lines : zm (cacheLines C hk) = [-2,3,17,4] := by decide
  have tg : vw (cacheTargets C hk) = [15,24] := by decide
  have mat : zm T = [-3,2,0,2] := by decide
  have input : BatchInput p C T hk m := by
    constructor <;> simp [p,lines,mat,tg,wordsAt_cons,m,b,c,d,Finsupp.update_apply]
  have fit (i : Fin 2) : Fits (atRow C T hk i) 5 := by
    constructor
    · intro j; fin_cases i <;> fin_cases j <;> decide
    · fin_cases i <;> decide
    · intro l j; fin_cases i <;> fin_cases l <;> fin_cases j <;> decide
    · fin_cases i <;> decide
  have ans : tableWords C T hk = [3,1,0,1,0,1,5,2,0,1,1,3] := by decide
  have proof := batch_runs (W := W) (sep.batch 5) le_rfl fit input
  rw [ans] at proof
  refine ⟨rfl,rfl,proof.result fun _ fr words => ⟨words,?_,?_,?_⟩⟩
  all_goals rw [fr _ (by simp [batchWrites,p,rowLen])]; simp [m,b,c,d,Finsupp.update_apply]

#print axioms empty_batch
#print axioms descending_pair
end CVPRelease.ShearRAM
