import ExactCVP.ReleaseCacheRAMBoundary

/-! # Checked runs with adjacent arrays, signed products and dirty scratch -/

namespace CVPRelease.CacheRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column Table dot basis)
open GramRAM (Packed Small DotInput DotLayout GramLayout dotText dotTicks dotWrites
  dotWidth dot_bits dot_fits dot_exact mem_dotWrites Placed code)
open Edge (ExactRun RowAt Fits)

variable {W : Window} {s u : Memory} {p q a m n w k : ℕ} {D : ℤ}
  {X : Data m n} {y : Column m} {S : Table m n}

open GramRAM (exampleA exampleTarget exampleMem example_input example_fits)
open RationalChart CVPBase

theorem example_rank : LinearIndependent ℚ (basis exampleA).col := by
  rw [linearIndependent_iff_gsLengthSq_pos]
  intro j
  rw [← Exact.lengthSq_eq]
  fin_cases j <;> decide

def testWindow : Window := ⟨258,285,90,by decide⟩
def testMatrix : ZM 2 2 := !![2,-7;0,3]

/-- Only the input, the descriptor registers and the independent matrix are set.
The pivots and the complete output may contain arbitrary old integers. -/
noncomputable def testMemory (s : Memory) : Memory :=
  let v := ((exampleMem s).update 230 270).update 231 11
  let u := ((v.update 232 1).update 233 281).update 234 285
  (((u.update 281 2).update 282 (-7)).update 283 0).update 284 3

theorem test_layout : Layout testWindow 264 258 270 2 2 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,?_,?_⟩ <;>
    exact apart_disjoint (.inl (by decide))

theorem test_input (s : Memory) :
    Initial 264 258 270 11 exampleA exampleTarget (testMemory s) := by
  have h := example_input s
  have keep (j : ℕ) (lo : 258 ≤ j) (hi : j < 264) : testMemory s j = exampleMem s j := by
    simp [testMemory,Finsupp.update_apply,show j ≠ 230 by omega,show j ≠ 231 by omega,
      show j ≠ 232 by omega,show j ≠ 233 by omega,show j ≠ 234 by omega,show j ≠ 281 by omega,
      show j ≠ 282 by omega,show j ≠ 283 by omega,show j ≠ 284 by omega]
  refine ⟨⟨?_,?_,?_,?_,fun j hj l => (keep _ (by omega) (by omega)).trans (h.xs j hj l)⟩,?_,?_⟩ <;>
    simp [testMemory,Finsupp.update_apply,h.dim,h.pivot,h.original,h.count]

theorem test_extra (s : Memory) : Resident testWindow 281 285 1 testMatrix (testMemory s) := by
  refine ⟨?_,?_,?_,?_,by decide,by decide,by decide⟩
  · simp [testMemory,Finsupp.update_apply]
  · simp [testMemory,Finsupp.update_apply]
  · simp [testMemory,Finsupp.update_apply]
  · rw [show zm testMatrix = [2,-7,0,3] by decide]
    simp [wordsAt_cons,testMemory,Finsupp.update_apply]

/-- The residual target is zero. The original target gives 5 and -3.
The first row's negative off-diagonal also detects an accidental transpose.
D differs from both Gram scales. The requested shear cut is strictly interior. -/
theorem signed_handoff (s : Memory) :
    Runs testWindow linkedText (testMemory s) 588 (linkedWrites 264 270 2 2)
      (fun u => WordsAt u 270 [2,-1,0,9,5,-3,2,9,1,2,11] ∧
        u 268 = 0 ∧ u 269 = 0 ∧ u 38 = 9 ∧ u 285 = s 285 ∧
        ShearRAM.BatchInput (shearPointers 270 2 281 285)
          (LevelReuse.extract 11 exampleA exampleTarget (GramCore.run exampleA exampleTarget 2))
          testMatrix (by decide : 1 ≤ 2) u) := by
  have run := linked_runs test_layout GramRAM.example_layout.sep (test_input s)
    example_rank example_fits (by decide) (by decide) (by decide) (test_extra s)
    (apart_disjoint (.inl (by decide))) (apart_disjoint (.inl (by decide))) (by decide)
  apply run.result
  intro u fr h
  refine ⟨?_,(h.ys.target 0).trans (by decide),(h.ys.target 1).trans (by decide),
    h.finalScale.trans (by decide),(fr 285 ?_).trans ?_,h.batch⟩
  · have flat := h.cache.flat
    rw [show words (LevelReuse.extract 11 exampleA exampleTarget
      (GramCore.run exampleA exampleTarget 2)) = [2,-1,0,9,5,-3,2,9,1,2,11] by decide] at flat
    exact flat
  · simp only [linkedWrites,fullWrites,prepareWrites,savedRegs,GramRAM.fullWrites,
      GramRAM.stageWrites,restoredRegs,writes,handoffWrites,Finset.mem_union,Finset.mem_insert,
      Finset.mem_singleton,mem_rg,GramRAM.mem_stageLocal,mem_bank,cells]
    omega
  · simp [testMemory,exampleMem,Finsupp.update_apply]

/-- Both input pointers and the cache pointer coincide at the empty endpoint.
Even the control word and the word after D are unrestricted on entry. -/
theorem all_empty (s : Memory) (dim : s 210 = 0) (pivot : s 211 = 258)
    (orig : s 212 = 258) (num : s 216 = 0) (base : s 230 = 258) (den : s 231 = 7) :
    Runs (⟨258,259,0,by decide⟩ : Window) fullText s 33 (fullWrites 258 258 0 0)
      (fun u => u 258 = 7 ∧ u 38 = 1 ∧ u 259 = s 259) := by
  let X₀ : Data 0 0 := fun i => Fin.elim0 i
  let y₀ : Column 0 := fun i => Fin.elim0 i
  let W₀ : Window := ⟨258,259,0,by decide⟩
  have lay : Layout W₀ 258 258 258 0 0 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by simp,by simp⟩
  have input : Initial 258 258 258 7 X₀ y₀ s :=
    ⟨⟨dim,pivot,orig,num,fun _ _ i => Fin.elim0 i⟩,base,den⟩
  apply (full_zero_columns (w := 0) lay (by simp) input (fun i => Fin.elim0 i)
    (by decide) (by decide) (by decide)).result
  exact fun _ fr h => ⟨h.2.1,h.2.2.1,fr 259 (by decide)⟩

#print axioms testWindow
#print axioms example_rank
#print axioms signed_handoff
#print axioms all_empty
end CVPRelease.CacheRAM
