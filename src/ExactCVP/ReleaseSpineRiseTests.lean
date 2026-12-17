import ExactCVP.ReleaseSpineRiseFixture

/-! # End-to-end tests on the scaled cache and arbitrary old contents -/

namespace CVPRelease.SpineRise

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open PickScan (Fraction power)
open Spine (Frame plan)
open SpineRAM (top record actual Stored)
variable {n b i j d lo hi : ℕ} {u v w : Memory} {p q : Fraction} {W : Window}
  {sq : Fin n → ℚ} {s : ℚ} {f g : Frame n} {fs : List (Frame n)}
variable {k L T : ℕ} {entry z e : State} {P : Program} {x : Text}

open WindowStep (testC testData)
open SpineRAM (front pivot bottom seed small middle large)
open NextNorm (pack Untouched)

/-- The original signed pair has both terms divisible by five. The
current row has index one, but the target uses index two from its parent.
The wrong index alone would give 1 instead of 2^48. -/
theorem unequal_indices (dirty : Memory) (after : Program) :
    let P := fixtureProgram after
    ∃ entry mid aux z : State, entry.pc = 7 ∧
      Joined 257 268 testData unequalValue testC unequalSeed P entry mid z 312 ∧
      mid.pc = 237 ∧ run P 645 mid = PMF.pure aux ∧ aux.pc = 310 ∧
      aux.mem 217 = 274 ∧ aux.mem 218 = 1 ∧
      WordsAt aux.mem 170 [1,18446744073709551616,1,1,1,1,1,
        25*2^144,25*2^96,1] ∧
      ratio (targetPair aux.mem) = 281474976710656 ∧
      ratio (targetPair aux.mem) ≠ Pick.qSq (ratio (inputPair aux.mem)) 2 1 ∧
      run P 684 mid = PMF.pure z ∧ z.pc = 312 ∧ z.halted = false ∧
      WordsAt z.mem 170 [0,-5,-1407374883553280,2,1,0,2,0,0,0] := by
  intro P
  obtain ⟨entry,mid,z,pc,_,_,both⟩ := fixture dirty after
    (by decide : 0 < unequalValue) unequal_value
  have up := both.up
  rw [unequal_plan] at up
  change Chain 268 _ _ _ [unequalHead,bottom] 2 P mid z 312 at up
  obtain ⟨_,_,aux,_,_,loc,round,reach,_⟩ := up.visit (show 1 < 2 by decide)
  rw [arrival_top,unequal_counts.1] at reach
  have done := up.placed.exec.span.run
  rw [unequal_counts.2.1] at done
  have result := round.visit.one.result
  have emit := result.emit up.schedule
  have final := up.finish (by decide)
  have midPC : mid.pc = 237 := by rw [both.down.pc,pc]
  have scale : ratio (targetPair aux.mem) = Pick.qSq unequalValue 2 2 := by
    have e : ratio (targetPair aux.mem) = Pick.qSq unequalHead.variance 2 unequalHead.result.index :=
      emit.scale
    rw [unequal_row.1] at e; exact e
  refine ⟨entry,mid,aux,z,pc,both,midPC,reach,?_,result.loaded.ptr,result.loaded.count,?_,
    scale.trans unequal_target.1,?_,done,both.run.2.1.trans (by rw [pc]),both.run.2.2,?_⟩
  · rw [round.visit.placed.exec.pc,text_size,round.pc,loc,midPC]
  · have words := result.words
    obtain ⟨num,den,mode⟩ := result.choice.emit 0 rfl (by decide)
    rw [num,den,mode] at words
    convert words using 1
    simp only [List.getElem_cons_zero,List.getElem_cons_succ]
    decide
  · rw [scale,emit.input]
    exact unequal_target.2.2.1
  · have words := final.words
    obtain ⟨num,den,mode⟩ := final.choice.original rfl
    rw [num,den,mode] at words
    convert words using 1
    simp only [List.getElem_cons_zero]
    decide

/-- A dirty three-row instance. The second and third returns both have
rank two and offset zero but use different modes, input pairs and targets. -/
theorem zero_cut (dirty : Memory) (after : Program) :
    let P := fixtureProgram after
    ∃ entry mid a c z : State, entry.pc = 7 ∧ mid.pc = 237 ∧
      (∀ r, 268 ≤ r → r < 286 → entry.mem r = dirty r) ∧
      run P 2717 entry = PMF.pure mid ∧ mid.mem 217 = 286 ∧ mid.mem 218 = 3 ∧
      run P 357 mid = PMF.pure a ∧ a.pc = 310 ∧ a.mem 217 = 280 ∧ a.mem 218 = 2 ∧
      WordsAt a.mem 170 [1,18446744073709551616,1,1,1,1,1,18014398509481984,4096,1] ∧
      run P 716 mid = PMF.pure c ∧ c.pc = 310 ∧ c.mem 217 = 274 ∧ c.mem 218 = 1 ∧
      WordsAt c.mem 170 [0,1,64,1,1,0,2,9*2^112,9*2^128,1] ∧
      run P 755 mid = PMF.pure z ∧ run P 3472 entry = PMF.pure z ∧
      z.pc = 312 ∧ z.halted = false ∧ z.mem 217 = 268 ∧ z.mem 218 = 0 ∧
      WordsAt z.mem 170 [0,-3,-55340232221128654848,1,0,0,2,0,0,0] ∧
      (∀ r, 140 ≤ r → r ≤ 169 → z.mem r = dirty r) ∧
      (∀ r, 257 ≤ r → z.mem r = mid.mem r) := by
  intro P
  obtain ⟨entry,mid,z,pc,old,table,both⟩ := fixture dirty after
    (by decide : 0 < small) SpineRAM.seed_value
  have up := both.up
  rw [SpineRAM.three_plan] at up
  change Chain 268 _ _ _ [front,pivot,bottom] 3 P mid z 312 at up
  obtain ⟨_,_,a,_,_,la,ra,reachA,_⟩ := up.visit (show 2 < 3 by decide)
  obtain ⟨_,_,c,_,_,lc,rc,reachC,_⟩ := up.visit (show 1 < 3 by decide)
  rw [arrival_top,three_counts.1] at reachA
  rw [arrival_more _ (show 1 < 2 by decide),arrival_top,roundTicks,three_counts.1,
    three_counts.2.1] at reachC
  have returned := up.placed.exec.span.run
  rw [three_counts.2.2] at returned
  have down := both.down.span.run
  rw [SpineRAM.three_time] at down
  have bot := ra.visit.one.result
  have piv := rc.visit.one.result
  have fst := up.finish (by decide)
  have midPC : mid.pc = 237 := by rw [both.down.pc,pc]
  have words := SpineRAM.three_rows both.down.proof.output
  refine ⟨entry,mid,a,c,z,pc,midPC,table,down,words.2.2.2.1,words.2.2.2.2,reachA,?_,
    bot.loaded.ptr,bot.loaded.count,?_,reachC,?_,piv.loaded.ptr,piv.loaded.count,?_,
    returned,SpineRAM.join_run down returned,both.run.2.1.trans (by rw [pc]),both.run.2.2,
    fst.loaded.ptr,fst.loaded.count,?_,?_,fun r high => preserved up.placed.exec.frame r (.inl high)⟩
  · rw [ra.visit.placed.exec.pc,text_size,ra.pc,la,midPC]
  · have row := bot.words
    obtain ⟨num,den,mode⟩ := bot.choice.emit 1 rfl (by decide)
    rw [num,den,mode] at row
    convert row using 1
    simp only [List.getElem_cons_zero,List.getElem_cons_succ]
    decide
  · rw [rc.visit.placed.exec.pc,text_size,rc.pc,lc,midPC]
  · have row := piv.words
    obtain ⟨num,den,mode⟩ := piv.choice.emit 0 rfl (by decide)
    rw [num,den,mode] at row
    convert row using 1
    simp only [List.getElem_cons_zero,List.getElem_cons_succ]
    decide
  · have row := fst.words
    obtain ⟨num,den,mode⟩ := fst.choice.original rfl
    rw [num,den,mode] at row
    convert row using 1
    simp only [List.getElem_cons_zero]
    decide
  · intro r lo hi
    have fr := both.down.proof.path.frame
    have same : mid.mem r = entry.mem r := by
      apply fr
      rw [SpineRAM.mem_writes,SpineRAM.mem_bank,NextNorm.mem_writes]
      omega
    exact (preserved up.placed.exec.frame r (.inr (.inl ⟨lo,hi⟩))).trans
      (same.trans (old r lo (by omega)))

/-- There are real, nonempty cache cells immediately below the only row.
No one of them is even read by the backward program. -/
theorem one_row (dirty : Memory) (after : Program) :
    let P := fixtureProgram after
    ∃ entry mid z : State, entry.pc = 7 ∧ mid.pc = 237 ∧ mid.mem 217 = 274 ∧ mid.mem 218 = 1 ∧
      run P 985 entry = PMF.pure mid ∧ run P 37 mid = PMF.pure z ∧
      run P 1022 entry = PMF.pure z ∧ z.pc = 312 ∧ z.halted = false ∧
      z.mem 217 = 268 ∧ z.mem 218 = 0 ∧
      WordsAt z.mem 170 [0,36893488147419103232,2,1,2,1,2,0,0,0] ∧
      (∀ r, 257 ≤ r → r < 268 → Untouched P mid 37 r) ∧
      (∀ r, 274 ≤ r → Untouched P mid 37 r) := by
  intro P
  let p : Fraction := ⟨36893488147419103232,2⟩
  obtain ⟨entry,mid,z,pc,_,_,both⟩ := fixture (p := p) dirty after
    (by decide : 0 < large) (by norm_num [p,large])
  let f := Spine.call testData 0 large 2
  have stop : f.result.variance = none := by unfold f; decide
  have one : plan testData large 2 = [f] := SpineRAM.singleton_plan stop
  have down := both.down.span.run
  have count : SpineRAM.fuel testData large testC p = 985 := by
    rw [SpineRAM.fuel,one,SpineRAM.loopFuel_single,SpineRAM.roundFuel,SpineRAM.bodyFuel,
      SpineRAM.armFuel,stop]
    have cost : SpineRAM.selectFuel testData testC f p = 956 := by unfold f p; decide
    rw [cost]; rfl
  rw [count] at down
  have up := both.up
  rw [one] at up
  have out := up.finish (by decide)
  obtain ⟨ret,ptr,nil,_,_,_,_,_,_,orig,no,_⟩ := singleton up
  obtain ⟨_,_,_,_,len,cursor,_⟩ := both.down.single stop
  refine ⟨entry,mid,z,pc,by rw [both.down.pc,pc],cursor,len,down,ret,
    SpineRAM.join_run down ret,both.run.2.1.trans (by rw [pc]),both.run.2.2,ptr,nil,?_,no,
    fun r high => up.placed.untouched (by omega) (.inr high)⟩
  have words := out.words
  rw [orig.1,orig.2.1,orig.2.2] at words
  convert words using 1
  unfold p f
  simp only [List.getElem_cons_zero]
  decide

#print axioms unequal_indices
#print axioms zero_cut
#print axioms one_row
end CVPRelease.SpineRise
