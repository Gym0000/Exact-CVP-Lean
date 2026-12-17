import ExactCVP.ReleaseSpineRiseBoundary

/-! # A nonzero placement with an arbitrary continuation and dirty memory -/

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

open WindowStep (testC testA testX testY testData test_rep test_full test_lengths)
open SpineRAM (front pivot bottom seed small middle large)
open NextNorm (pack)

def fixtureProgram (after : Program) :=
  List.replicate 7 (.halt : Instr) ++ (joinedProgram 7 ++ after)

theorem fixture_site (after : Program) : At (fixtureProgram after) 7 (joinedProgram 7) := by
  have h := (At.self (fixtureProgram after)).right.left
  rw [List.length_replicate,Nat.zero_add] at h
  exact h

/-- In addition to all scratch and output cells, the entire future table
may start dirty. The cache ends immediately before the table. -/
theorem fixture (dirty : Memory) (after : Program)
    (pos : 0 < s) (val : (p.num : ℚ) / p.den = s) :
    ∃ entry mid z : State, entry.pc = 7 ∧
      (∀ r, 140 ≤ r → r ≤ 179 → entry.mem r = dirty r) ∧
      (∀ r, 268 ≤ r → r < 286 → entry.mem r = dirty r) ∧
      Joined 257 268 testData s testC p (fixtureProgram after) entry mid z 312 := by
  have lay : SpineRAM.Layout 257 268 2 := ⟨le_rfl, by decide, .inl (by decide)⟩
  have den : 0 < testC.denominator := test_rep.pos
  obtain ⟨v, input, ptr, keep⟩ := SpineRAM.dirty_input dirty lay.high den 268 p
  let entry : State := {LinftySVP.Algorithm.init v with pc := 7}
  obtain ⟨mid,z,both⟩ := joined_placed (entry := entry) test_rep test_full (by decide)
    lay pos val input ptr rfl (fixture_site after) (show 7+305 ≤ 312 by decide)
  rw [test_lengths] at both
  refine ⟨entry,mid,z,rfl,fun r lo hi => keep _ ?_,fun r lo hi => keep _ ?_,both⟩
  all_goals
    simp only [SpineRAM.ports, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg,
      show CacheRAM.cells 2 = 11 from rfl]
    omega

/-- Change the variance so that the first window straddles the first
pivot. The first zero gap is at index two, the next call chooses one. -/
def unequalSeed : Fraction := ⟨-5, -1407374883553280⟩
def unequalValue : ℚ := Pick.fraction 1 281474976710656
def unequalHead := Spine.call testData 0 unequalValue 2

theorem unequal_value : (unequalSeed.num : ℚ) / unequalSeed.den = unequalValue := by
  rw [unequalValue, Pick.fraction_eq _ _ (by decide)]
  norm_num [unequalSeed]

theorem unequal_row :
    unequalHead.result.index = 2 ∧ unequalHead.finish = 1 ∧
    unequalHead.result.variance = some large ∧
    record unequalHead unequalSeed = [0,-5,-1407374883553280,2,1,0] := by decide

theorem unequal_plan : plan testData unequalValue 2 = [unequalHead,bottom] := by
  rw [plan, Spine.run]
  change unequalHead :: (match unequalHead.result.variance with
    | none => []
    | some q => Spine.run testData 2 2 unequalHead.finish q) = _
  rw [unequal_row.2.2.1,unequal_row.2.1]
  change unequalHead :: Spine.run testData 2 (1+1) 1 large = _
  rw [Spine.run]
  change unequalHead :: bottom :: (match bottom.result.variance with
    | none => []
    | some q => Spine.run testData 2 1 bottom.finish q) = _
  rw [SpineRAM.bottom_values.2.1]

theorem unequal_target :
    Pick.qSq unequalValue 2 2 = 281474976710656 ∧
    Pick.qSq unequalValue 2 1 = 1 ∧
    Pick.qSq unequalValue 2 2 ≠ Pick.qSq large 2 1 ∧
    bottom.result.index = 1 := by decide

theorem unequal_counts : ticks [unequalHead,bottom] 1 = 644 ∧
    fuel [unequalHead,bottom] 2 = 684 ∧ arrival [unequalHead,bottom] 2 0 = 647 := by
  have tk : ticks [unequalHead,bottom] 1 = 644 := by
    rw [ticks, optTicks_succ (show 0 < [unequalHead,bottom].length by decide)]
    change 25+(1+parentTicks 2 unequalHead.result.index) = _
    rw [unequal_row.1]; decide
  refine ⟨tk,?_⟩
  simp only [arrival, fuel_succ,fuel_zero,roundTicks,tk,ticks_zero]
  decide

theorem three_counts : ticks [front,pivot,bottom] 2 = 356 ∧
    ticks [front,pivot,bottom] 1 = 356 ∧ fuel [front,pivot,bottom] 3 = 755 := by
  have a : ticks [front,pivot,bottom] 2 = 356 := by decide
  have b : ticks [front,pivot,bottom] 1 = 356 := by decide
  refine ⟨a,b,?_⟩
  simp only [fuel_succ, fuel_zero, roundTicks, a,b,ticks_zero]

/-- The reference test compares every output field, including the raw
unreduced pair and the zero sentinel of the original branch. -/
theorem Result.words {hj : j < fs.length} (r : Result d p fs j hj v) :
    WordsAt v 170 (record fs[j] (actual p j fs[j]) ++
      [(fs[j].cols : ℤ),v 177,v 178,v 179]) := by
  simp only [record, List.cons_append, List.nil_append, wordsAt_cons, wordsAt_nil, and_true]
  exact ⟨r.loaded.start,r.loaded.num,r.loaded.den,r.loaded.index,r.loaded.cut,r.loaded.flag,
    r.loaded.cols⟩

#print axioms fixtureProgram
#print axioms fixture
#print axioms unequal_plan
#print axioms unequal_target
#print axioms unequal_counts
#print axioms three_counts
end CVPRelease.SpineRise
