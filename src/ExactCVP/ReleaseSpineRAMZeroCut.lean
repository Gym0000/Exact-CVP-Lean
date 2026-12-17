import ExactCVP.ReleaseSpineRAMBoundary

/-!
# A maximal-length run with a signed, unreduced seed

The first variance is 2⁻⁶⁴. The first two records start at zero but are
distinct. The next variance is 1/64, then 2⁶⁴, and the last call still
uses budget two on a one-column suffix.
-/

namespace CVPRelease.SpineRAM

open PickScan (Fraction)
open NextNorm (pack)
open Spine (plan)

open WindowStep (testData testC)
open FasterSVP.GDD26.Lib.Binary (gcdIterations gcdIterations_step gcdIterations_zero)

def seed : Fraction := ⟨-3,-55340232221128654848⟩
def small : ℚ := Pick.fraction 1 18446744073709551616
def middle : ℚ := Pick.fraction 1 64
def large : ℚ := 18446744073709551616

def front := Spine.call testData 0 small 2
def pivot := Spine.call testData 0 middle 2
def bottom := Spine.call testData 1 large 2

theorem seed_value : (seed.num : ℚ) / seed.den = small := by
  rw [small, Pick.fraction_eq _ _ (by decide)]
  norm_num [seed]

theorem front_values : front.finish = 0 ∧ front.result.variance = some middle ∧
    record front seed = [0,-3,-55340232221128654848,1,0,0] := by decide

theorem pivot_values : pivot.finish = 1 ∧ pivot.result.variance = some large ∧
    record pivot (pack pivot.variance) = [0,1,64,1,1,0] := by decide

theorem bottom_values : bottom.finish = 2 ∧ bottom.result.variance = none ∧
    record bottom (pack bottom.variance) = [1,18446744073709551616,1,1,1,1] := by decide

theorem three_plan : plan testData small 2 = [front,pivot,bottom] := by
  unfold plan
  rw [Spine.run]
  change front :: (match front.result.variance with
    | none => []
    | some q => Spine.run testData 2 2 front.finish q) = _
  rw [front_values.2.1, front_values.1]
  change front :: Spine.run testData 2 (1+1) 0 middle = _
  rw [Spine.run]
  change front :: pivot :: (match pivot.result.variance with
    | none => []
    | some q => Spine.run testData 2 1 pivot.finish q) = _
  rw [pivot_values.2.1, pivot_values.1]
  change front :: pivot :: Spine.run testData 2 (0+1) 1 large = _
  rw [Spine.run]
  change front :: pivot :: bottom :: (match bottom.result.variance with
    | none => []
    | some q => Spine.run testData 2 0 bottom.finish q) = _
  rw [bottom_values.2.1]

theorem front_time : callFuel testData testC front seed = 953 := by
  let xs := Pick.suffixData testData 0
  let ht : WindowStep.cut xs small 2 < 2-0 := by unfold xs; decide
  have cost : WindowStep.fuel xs small 2 = 921 := by unfold xs; decide
  let r := NextNorm.raw testC 0 seed xs small ht
  have nz : r.den.natAbs ≠ 0 := by unfold r ht xs; decide
  have nz' : r.num.natAbs ≠ 0 := by unfold r ht xs; decide
  have mod₁ : r.num.natAbs % r.den.natAbs = r.num.natAbs := by unfold r ht xs; decide
  have mod₂ : r.den.natAbs % r.num.natAbs = 0 := by unfold r ht xs; decide
  change NextNorm.fuel testC 0 seed xs small = _
  rw [NextNorm.fuel, cost, NextNorm.tailFuel, dite_eq_left ht]
  change 921 + NextNorm.armFuel r.num r.den = _
  rw [NextNorm.armFuel_eq, gcdIterations_step _ _ nz, mod₁, gcdIterations_step _ _ nz',
    mod₂, gcdIterations_zero]

theorem pivot_time : callFuel testData testC pivot (pack pivot.variance) = 993 := by
  let xs := Pick.suffixData testData 0
  let ht : WindowStep.cut xs middle 2 < 2-0 := by unfold xs; decide
  have cost : WindowStep.fuel xs middle 2 = 967 := by unfold xs; decide
  let r := NextNorm.raw testC 0 (pack middle) xs middle ht
  have nz : r.den.natAbs ≠ 0 := by unfold r ht xs; decide
  have rem : r.num.natAbs % r.den.natAbs = 0 := by unfold r ht xs; decide
  change NextNorm.fuel testC 0 (pack middle) xs middle = _
  rw [NextNorm.fuel, cost, NextNorm.tailFuel, dite_eq_left ht]
  change 967 + NextNorm.armFuel r.num r.den = _
  rw [NextNorm.armFuel_eq, gcdIterations_step _ _ nz, rem, gcdIterations_zero]

theorem three_counts :
    roundFuel testData testC front seed = 982 ∧
    roundFuel testData testC pivot (pack pivot.variance) = 1022 ∧
    roundFuel testData testC bottom (pack bottom.variance) = 708 := by
  have last : callFuel testData testC bottom (pack bottom.variance) = 683 := by decide
  simp only [roundFuel, bodyFuel, armFuel, selectFuel, front_values.2.1, pivot_values.2.1,
    bottom_values.2.1, front_time, pivot_time, last]
  decide

theorem three_time : fuel testData small testC seed = 2717 := by
  rw [fuel, three_plan, loopFuel_cons, loopFuel_cons, loopFuel_single,
    three_counts.1, three_counts.2.1, three_counts.2.2]

#print axioms seed
#print axioms three_plan
#print axioms three_counts
#print axioms three_time

end CVPRelease.SpineRAM
