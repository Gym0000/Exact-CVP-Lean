import ExactCVP.ReleaseCorrFuelGridTest
import ExactCVP.ReleaseCorrFuelPairRun

/-! # Two calls on the very same generated table -/

namespace CVPRelease.CorrFuel

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add Instr)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

namespace Boundary

theorem two_indices (s : Memory) (j : ℕ) (hj : j = 0 ∨ j = 1) :
    let start := (fixture s).update 136 (j:ℤ)
    let W := gridWindow 1 2 3 258 266 0
    Runs W (.seq buildText pairText) start (buildTicks 1 2 3 + pairTicks 1 2 3 0)
      (buildWrites 1 2 3 266 ∪ pairWrites)
      (fun z => z 226 = 19 ∧ z 126 = (if j = 0 then 15 else 19) ∧ z 265 = 11) := by
  intro start W
  have args : SelectArgs 1 2 258 0 1 start := by
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;> simp [start,fixture,Finsupp.update_apply]
  have data : WordsAt start 258 (Spec.basisFields sample) := by
    rw [fields]
    simp [start,fixture,Finsupp.update_apply,wordsAt_cons]
  have free : start 134 = 266 := by simp [start,fixture,Finsupp.update_apply]
  have build := build_run (a := 266) (by decide : 257 < 258) (by decide) free args data
  have hi : 1 < (GridRAM.output sample).length := by rw [sample_grid.1]; decide
  have next : j < (GridRAM.output sample).length := by omega
  have h : Runs (gridWindow 1 2 (Grid.entryBits sample) 258 266 0) (.seq buildText pairText) start
      (buildTicks 1 2 (Grid.entryBits sample) + pairTicks 1 2 (Grid.entryBits sample) 0)
      (buildWrites 1 2 (Grid.entryBits sample) 266 ∪ pairWrites)
      (fun z => z 226 = 19 ∧ z 126 = (if j = 0 then 15 else 19) ∧ z 265 = 11) := by
    refine build.seq ?_
    intro u fr b
    have idx : u 136 = (j:ℤ) := by
      rw [fr 136 (by rw [mem_build]; omega)]
      simp [start,Finsupp.update_apply]
    apply (pair_run (by decide : 257 < 258) (by decide : 257 < 266) b.args idx b.data
      b.grid hi next).result
    rintro z keep ⟨first,out⟩
    rw [sample_grid.2.2.1] at first
    refine ⟨first,out.cap.trans ?_,?_⟩
    · rcases hj with rfl | rfl <;> decide +kernel
    · rw [(pair_kept keep).high 265 (by decide), fr 265 (by rw [mem_build]; omega)]
      simp [start,fixture,Finsupp.update_apply]
  rw [field_bits] at h
  exact h

#print axioms two_indices

end Boundary
end CVPRelease.CorrFuel
