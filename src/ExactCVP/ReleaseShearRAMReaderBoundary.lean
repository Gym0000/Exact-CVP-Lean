import ExactCVP.ReleaseShearRAMBatchBoundary

/-! # Test the physical handoff from a prepared cache to the level reader -/

namespace CVPRelease.ShearRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

open CVP.BinaryFiber CVPBase RationalChart

/-- Two independent columns (2,0) and (1,1). The cache row is (4,2)
and the target word is -6. The offset -3/2 and later coefficient 1/2
occupy six words including the masked pair. A suffix of 4 gives -7/2. -/
theorem prepared_reader (dirty : Memory) :
    let d := (((((dirty.update 210 2).update 211 0).update 212 258).update 213 260).update
      214 261).update 215 265
    let r := ((d.update 248 2).update 249 265).update 250 271
    let c := ((r.update 258 4).update 259 2).update 260 (-6)
    let a := (((c.update 261 1).update 262 0).update 263 0).update 264 1
    let m := (a.update 271 0).update 272 4
    let W : Window := ⟨258,273,42,by decide⟩
    Runs W text m 501 (writes 265 2) (fun u => WordsAt u 265 [-3,2,0,1,1,2]) ∧
    Runs W readText m 1100 (writes 265 2 ∪ CenterRAM.writes)
      (fun u => u 222 = -7 ∧ u 223 = 2 ∧ u 225 = dirty 225) := by
  intro d r c a m W
  let B : Spec.Basis 2 (15*0+2) := !![2,1;0,1]
  let t : Fin 2 → ℚ := ![-3,0]
  let M : Maps (15*0) 2 := fun i => Fin.elim0 i
  let hk : 1 ≤ 15*0+2 := by decide
  let i : Fin 1 := 0
  let j := i.castLE hk
  let v : Fin 1 → ℤ := fun _ => 0
  let y : Fin (15*0+2-1) → ℤ := fun _ => 4
  let p : Pointers := ⟨258,260,261,265⟩
  let x := fromCache (LevelReuse.prepare B t) (Shear.T M 0) j
  have full : LinearIndependent ℚ B.col := by
    apply Matrix.linearIndependent_cols_of_det_ne_zero
    change (!![2,1;0,1] : Matrix (Fin 2) (Fin 2) ℚ).det ≠ 0
    norm_num [Matrix.det_fin_two]
  have lay : Layout W (15*0+2) p := by
    refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,?_⟩
    all_goals first | decide | unfold apart; decide
  have sz : Sizes x 3 := by
    constructor
    · intro l; fin_cases l <;> decide
    · decide
    · intro l j; fin_cases l <;> fin_cases j <;> decide
  have line : vw x.L = [4,2] := by decide
  have tar : x.b = -6 := by decide
  have mat : zm x.T = [1,0,0,1] := by decide
  have input : Input p x m := by
    refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
    all_goals simp [p,line,mat,tar,wordsAt_cons,m,a,c,r,d,Finsupp.update_apply,
      show x.i.val = 0 by rfl]
  have reader : Reader W p.dst 271 (ChartBasis.concat (15*0+2) v y) m := by
    have xs : vw (ChartBasis.concat (15*0+2) v y) = [0,4] := by decide
    refine ⟨⟨by decide,by decide,by unfold apart; decide⟩,?_,?_,?_,?_⟩
    all_goals simp [p,m,a,c,r,d,xs,wordsAt_cons,Finsupp.update_apply]
  have small (l : Fin (15*0+2)) : bits (ChartBasis.concat (15*0+2) v y l) ≤ 3 := by
    fin_cases l <;> decide
  constructor
  · have h := level_resident hk full lay sz (by decide) input reader
    have ans : LevelReuse.words (LevelReuse.prepare B t) M 0 j = [-3,2,0,1,1,2] := by decide
    exact h.result fun _ _ out => ans ▸ out.2
  · have h := read_runs hk full lay sz input reader small (by decide)
    have value : levelCenter B M 0 hk t y i v = (⟨-7,2,by decide,by decide⟩ : ℚ) := by
      obtain ⟨_,init,cols,_⟩ := LevelReuse.scalar M 0 t full (i.castLE hk)
      rw [(CenterBits.levelCenter_fraction B M 0 hk t y i v).1,← init,← cols]
      let f := LevelReuse.row (LevelReuse.prepare B t) M 0 j
      let o := LevelReuse.initial (LevelReuse.prepare B t) M 0 j
      have num : CenterBits.dotNum (CenterBits.dotDen o f) o f
          (ChartBasis.concat (15*0+2) v y) = -14 := by decide
      have den : CenterBits.dotDen o f = 4 := by decide
      rw [num,den]
      rw [← Rat.num_div_den (⟨-7,2,by decide,by decide⟩ : ℚ)]
      change ((-14 : ℤ) : ℚ) / ((4 : ℕ) : ℚ) = ((-7 : ℤ) : ℚ) / ((2 : ℕ) : ℚ)
      norm_num
    rw [value] at h
    refine h.result fun _ fr out => ⟨out.num,out.den,?_⟩
    rw [fr _ (by simp [writes,p,rowLen,CenterRAM.mem_writes])]
    simp [m,a,c,r,d,Finsupp.update_apply]

#print axioms prepared_reader
end CVPRelease.ShearRAM
