import ExactCVP.ReleaseDedupPayloadExamples

/-! # One group with two different sets of representatives -/

namespace CVPRelease.DedupPayload

open LinftySVP.Algorithm
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, run → execute,
  addressBits → addrBits, bits → bitCount
open Split (IntTable)
open DistinctRows (Bases chosen Materialized workspace)
open Edge (TableAt FitsTable)
open LabelMaterial (Pairs IdsAt idTable mids deltas)

namespace Test

def coefficients : IntTable 3 1 := ![![0], ![2], ![4]]
def cleared : Twice.Cleared 1 1 := ⟨![![1]], ![0], ![0]⟩
def repeated : Pairs 6 3 := ![(0,1), (1,0), (1,2), (0,1), (2,0), (0,2)]
def mid := mids cleared coefficients 0 repeated
def diff := deltas cleared coefficients repeated

theorem one_group : ∀ i, Twice.label (coefficients (repeated i).1)
    (coefficients (repeated i).2) = 0 := by
  intro i
  funext j
  fin_cases i <;> fin_cases j <;> decide

theorem mid_positions : chosen 3 mid = [2,3,5] := by decide
theorem diff_positions : chosen 3 diff = [1,3,4,5] := by decide

/-- At the first output position W' keeps (1,2), whereas Z' keeps
(1,0). The final source record (0,2) survives both projections. -/
theorem independent :
    representatives coefficients repeated (cleared.midRow 0) = [(1,2),(0,1),(0,2)] ∧
    representatives coefficients repeated cleared.diffRow = [(1,0),(0,1),(2,0),(0,2)] := by
  decide

def groupWindow := window 312 6 1 3
def groupBases := DistinctRows.adjacent 258 6 1

theorem group_layout : Layout groupWindow groupBases 288 300 6 1 :=
  adjacent_layout (base := 258) (by decide) (by decide)

/-- The addresses in both tests are identical across calls. The actual
payload buffer has duplicate ID pairs and both orientations of two pairs. -/
theorem mid_run {s : Mem} (args : AutoArgs s groupBases 288 300 6 1)
    (rows : TableAt s 258 mid) (pairs : IdsAt s 288 repeated) :
    Runs groupWindow autoDedup s (autoTicksFor 6 1 3 3) (autoWrites groupBases 300 6 1 3)
      (fun z => z 22 = 3 ∧ WordsAt z 276 [2,3,5] ∧ WordsAt z 282 [6,2,4] ∧
        WordsAt z 300 [1,2,0,1,0,2]) := by
  have path := auto_W'_run (C := cleared) (A := coefficients) (h := 0) group_layout args rows pairs
    (by decide) (by decide)
  change Runs groupWindow autoDedup s (autoTicksFor 6 1 (dataWidth mid)
    (chosen (dataWidth mid) mid).length) (autoWrites groupBases 300 6 1
    (chosen (dataWidth mid) mid).length) (GroupResult s groupBases 288 300 (dataWidth mid)
    coefficients repeated (cleared.midRow 0) mid) at path
  rw [show dataWidth mid = 3 by decide, mid_positions] at path
  apply path.result
  intro z _ res
  have ps := res.physical.positions
  have xs := res.physical.rows
  have ys := res.physical.pairs
  rw [mid_positions] at ps xs ys
  exact ⟨xs.count, ps, xs.words, ys.words⟩

theorem diff_run {s : Mem} (args : AutoArgs s groupBases 288 300 6 1)
    (rows : TableAt s 258 diff) (pairs : IdsAt s 288 repeated) :
    Runs groupWindow autoDedup s (autoTicksFor 6 1 3 4) (autoWrites groupBases 300 6 1 4)
      (fun z => z 22 = 4 ∧ WordsAt z 276 [1,3,4,5] ∧ WordsAt z 282 [2,-2,4,-4] ∧
        WordsAt z 300 [1,0,0,1,2,0,0,2]) := by
  have path := auto_Z'_run (C := cleared) (A := coefficients) group_layout args rows pairs
    (by decide) (by decide)
  change Runs groupWindow autoDedup s (autoTicksFor 6 1 (dataWidth diff)
    (chosen (dataWidth diff) diff).length) (autoWrites groupBases 300 6 1
    (chosen (dataWidth diff) diff).length) (GroupResult s groupBases 288 300 (dataWidth diff)
    coefficients repeated cleared.diffRow diff) at path
  rw [show dataWidth diff = 3 by decide, diff_positions] at path
  apply path.result
  intro z _ res
  have ps := res.physical.positions
  have xs := res.physical.rows
  have ys := res.physical.pairs
  rw [diff_positions] at ps xs ys
  exact ⟨xs.count, ps, xs.words, ys.words⟩

end Test

#print axioms Test.mid_positions
#print axioms Test.diff_positions
#print axioms Test.group_layout
#print axioms Test.one_group
#print axioms Test.independent
#print axioms Test.mid_run
#print axioms Test.diff_run

end CVPRelease.DedupPayload
