import ExactCVP.ReleaseGroupBuildSigned
import ExactCVP.ReleaseGroupBuildIntegration

/-! # A nonzero placement and a concrete extraction from dirty memory -/

namespace CVPRelease.GroupBuild

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (TableAt RowAt Fits FitsTable ExactRun)
open Split (IntTable)
open LabelMaterial (Pairs)
open GroupSlice (packed records)
open TileRows (chosen)

namespace Test

def caller : Program := List.replicate 11 .halt ++ program 11 ++ [.halt]

noncomputable def start (t : State) : State :=
  { t with mem := entry t.mem, pc := 11, halted := false }

theorem embedded : At caller 11 (program 11) := by
  intro i hi
  rw [caller, List.getElem?_append_left (by simp; omega),
    List.getElem?_append_right (by simp)]
  simp

/-- The enclosing halt has not been executed. Every prefix leaves the
two sentinels and the unused part of the descriptor array untouched. -/
theorem placed (t : State) :
    ∃ z k, k ≤ 1988 ∧ run caller k (start t) = PMF.pure z ∧ z.pc = 426 ∧ z.halted = false ∧
      z.time ≤ t.time + timeBound 5 2 2 1 3 9 ∧ Check t.mem z.mem ∧
      ∀ j ≤ k, ∀ y ∈ (run caller j (start t)).support,
        y.mem 257 = t.mem 257 ∧ ∀ i, 339 ≤ i → y.mem i = t.mem i := by
  obtain ⟨z,k,ex⟩ := build_placed (t := start t) layout (data t.mem) bounds rfl embedded
  have ceil : inputBits bases 3 2 (11+415) = 9 := by decide
  have cost : z.time ≤ t.time + timeBound 5 2 2 1 3 (inputBits bases 3 2 (11+415)) := ex.price
  rw [ceil] at cost
  refine ⟨z,k,ex.bound,ex.result,ex.pc,ex.live,cost,read_back ex.output,?_⟩
  intro j hj y hy
  have pre := (ex.inputs j hj y hy).2
  have tail := pre.suffix
  rw [count] at tail
  exact ⟨(pre.parked 257 (by decide) (by decide)).trans (outside t.mem _ (by decide) (by decide)),
    fun i hi => (tail i hi).trans (outside t.mem i (by omega) (by omega))⟩

theorem first_valid : 0 < groups firstRows pairs := by rw [count]; decide

theorem first_size : selectedCount firstRows pairs 0 first_valid = 3 := by
  unfold selectedCount
  simp only [chosen_order]
  decide

def picked (z : Memory) : Prop :=
  z 22 = 3 ∧ z 216 = 2 ∧ z 249 = 375 ∧ z 204 = 335 ∧
  WordsAt z 345 [8,-13,8,-13,8,-13] ∧ WordsAt z 355 [10,-15,-10,15,10,-15] ∧
  WordsAt z 365 [0,1,1,0,0,1] ∧ TableAt z 316 ![![4,-12],![-16,18]]

theorem read_pick {W : Window} {c y z : Memory}
    (d : Taken W bases original firstRows secondRows shift pairs 0 first_valid c y z)
    {s : Memory} (old : Result bases original firstRows secondRows shift pairs (entry s) c) :
    picked z := by
  have output := d.output
  have startWord : c 335 = 2 := (read_back old).2.2.2.2.2.2.1 ⟨0, by decide⟩
  have off : z 216 = 2 := by
    rw [output.start]
    exact (d.setup.frame 335 (by decide)).trans startWord
  have cnt := output.count
  change z 22 = (selectedCount firstRows pairs 0 first_valid : ℤ) at cnt
  rw [first_size] at cnt
  have w := output.mid.words
  have t := output.delta.words
  have ids := output.words
  simp only [chosen_order] at w t ids
  have other := d.other
  rw [others] at other
  exact ⟨cnt, off, d.next, output.args.desc, w, t, ids, other⟩

/-- Index zero selects the three occurrences with odd signed difference.
In the sorted table this slice starts at offset two. -/
theorem signed_slice (s : Memory) :
    Runs (sliceWindow bases 3 5 2 2 1 3) buildAndSlice (entry (s.update 209 0)) 2312
      (combinedWrites bases 5 2 2 1 2 3) picked := by
  have idx : entry (s.update 209 0) 209 = ((0 : ℕ) : ℤ) := by
    simp [entry, install, payload, Finsupp.update_apply]
  have path := build_then_slice layout (data (s.update 209 0)) bounds idx first_valid
  dsimp only at path
  have cost : combinedTicks 5 2 2 1 (selectedCount firstRows pairs 0 first_valid) = 2312 := by
    rw [first_size]
    decide
  have frame : combinedWrites bases 5 2 2 1 (groups firstRows pairs)
      (selectedCount firstRows pairs 0 first_valid) = combinedWrites bases 5 2 2 1 2 3 := by
    rw [first_size, count]
  rw [cost, frame] at path
  apply path.result
  rintro z _ ⟨c,y,k,_,_,old,_,d⟩
  exact read_pick d old

#print axioms caller
#print axioms embedded
#print axioms placed
#print axioms first_size
#print axioms read_pick
#print axioms signed_slice

end Test
end CVPRelease.GroupBuild
