import ExactCVP.ReleaseHashBlockStream

/-! # Boundary executions of the fixed program -/

namespace CVPRelease.HashBlock

open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPRelease.Edge (ExactRun)

namespace Boundary

/-- The three input words occupy the cells immediately before the output. -/
def singleton : Block 1 := ⟨fun _ _ => 3, fun _ _ => 7, fun _ _ => 9⟩

theorem singleton_widths : Widths singleton 2 3 5 1 3 1024 11 := by
  apply Widths.of_lt (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  intro i j
  simp only [singleton]
  decide

/-- Negative nonmultiple of D. Euclidean remainder gives 3062 and the
subtraction of 1024 occurs after division by three. -/
theorem negative_product :
    (5 : ℤ) * (((3 : ℤ) / 2^1) - 3) = -10 ∧
    (-10 : ℤ) % (blocks 2 * 3) = 3062 ∧
    high (blocks 2) 3 5 (-2) = 1020 ∧ valueAt 2 3 5 1 3 3 1024 = -4 := by
  decide

theorem singleton_fields :
    fields (input (by decide) singleton 2 3 5 1 3 1024) =
      [2, -4,-4,-4,-4, 5,5,5,5, 6,6,6,6] := by
  decide

theorem singleton_encoded {m : Memory} (a : m 258 = 3) (b : m 259 = 7) (c : m 260 = 9) :
    BlockABI.Encoded m 258 singleton := by
  refine ⟨?_, ?_, ?_⟩ <;> intro i j <;> fin_cases i <;> fin_cases j
  · exact a
  · exact b
  · exact c

/-- All thirteen fields, exact return and physical prefix frame in any host.
No hypothesis is imposed on the wire pointer, old output or scratch words. -/
theorem singleton_placed {H : Program} {s : State}
    (a : s.mem 258 = 3) (b : s.mem 259 = 7) (c : s.mem 260 = 9)
    (req : BlockABI.Request s.mem 1 2 258 261 3 5 1 3 1024)
    (live : s.halted = false) (here : At H s.pc (code s.pc)) :
    ∃ v, run H 207 s = PMF.pure v ∧ v.pc = s.pc+68 ∧ v.halted = false ∧
      v.mem 202 = 261 ∧ v.mem 203 = 13 ∧ v.mem 204 = s.mem 204 ∧
      WordsAt v.mem 261 [2, -4,-4,-4,-4, 5,5,5,5, 6,6,6,6] ∧
      ∀ j ≤ 207, ∀ z ∈ (run H j s).support, ∀ i : ℕ,
        (210 ≤ i ∧ i ≤ 255) ∨ (257 ≤ i ∧ i < 261) ∨ 274 ≤ i → z.mem i = s.mem i := by
  have lay : Layout (window 1 2 258 261 11) 1 2 258 261 :=
    layout_window (by decide) (by decide) (apart_disjoint (.inl le_rfl))
  obtain ⟨v, path, done⟩ := program_placed (by decide) (by decide) (by decide) (by decide)
    (singleton_encoded a b c) req lay singleton_widths le_rfl live here
  have hv : v ∈ (run H (ticks 2) s).support := by rw [path.run_eq]; simp
  have data : WordsAt v.mem 261 (fields (input (by decide) singleton 2 3 5 1 3 1024)) :=
    done.fields.data
  rw [singleton_fields] at data
  refine ⟨v, path.run_eq, path.pc, path.live, done.fields.base, done.fields.count,
    (path.kept lay le_rfl hv).1, data, ?_⟩
  intro j hj z hz i hi
  apply path.frame (j := j) hj hz
  rw [mem_writes, mem_scratch]
  omega

/-- Two distinct rows and two distinct columns in each input plane. -/
def asymmetric : Block 2 :=
  ⟨fun i j => 2*i.val+j.val, fun i j => 4+2*i.val+j.val, fun i j => 8+2*i.val+j.val⟩

theorem asymmetric_widths : Widths asymmetric 3 1 1 0 1 (-2) 4 := by
  apply Widths.of_lt (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  intro i j
  simp only [asymmetric]
  omega

/-- Coordinate 2 repeats coordinate 0 independently on each axis.
The third plane starts with 8,10,8 because CA was transposed. -/
theorem asymmetric_fields :
    fields (input (by decide) asymmetric 3 1 1 0 1 (-2)) =
      [3, 59050,2,59050, 3,4,3, 59050,2,59050,
          4,5,4, 6,7,6, 4,5,4, 8,10,8, 9,11,9, 8,10,8] := by
  decide

theorem asymmetric_encoded {m : Memory} (a : WordsAt m 286 [0,1,2,3])
    (b : WordsAt m 290 [4,5,6,7]) (c : WordsAt m 294 [8,9,10,11]) :
    BlockABI.Encoded m 286 asymmetric := by
  refine ⟨Edge.tableAt_iff_words.mpr ?_, Edge.tableAt_iff_words.mpr ?_,
    Edge.tableAt_iff_words.mpr ?_⟩
  · exact a
  · exact b
  · exact c

/-- Reverse adjacency. The first input word is immediately after the
last padded output. Both the start and end of the output are exercised. -/
theorem asymmetric_runs {m : Memory} (a : WordsAt m 286 [0,1,2,3])
    (b : WordsAt m 290 [4,5,6,7]) (c : WordsAt m 294 [8,9,10,11])
    (req : BlockABI.Request m 2 3 286 258 1 1 0 1 (-2)) :
    Runs (window 2 3 286 258 4) program m 437 (writes 258 3)
      (fun u => u 202 = 258 ∧ u 203 = 28 ∧
        WordsAt u 258 [3, 59050,2,59050, 3,4,3, 59050,2,59050,
          4,5,4, 6,7,6, 4,5,4, 8,10,8, 9,11,9, 8,10,8] ∧
        ∀ i : ℕ, 286 ≤ i → u i = m i) := by
  have lay : Layout (window 2 3 286 258 4) 2 3 286 258 :=
    layout_window (by decide) (by decide) (apart_disjoint (.inr le_rfl))
  apply (program_runs (by decide) (by decide) (by decide) (by decide) (asymmetric_encoded a b c)
    req lay asymmetric_widths le_rfl).result
  intro u fr done
  have data : WordsAt u 258 (fields (input (by decide) asymmetric 3 1 1 0 1 (-2))) :=
    done.fields.data
  rw [asymmetric_fields] at data
  exact ⟨done.fields.base, done.fields.count, data, fun i hi =>
    fr i (by rw [mem_writes, mem_scratch]; omega)⟩

end Boundary
end CVPRelease.HashBlock

#print axioms CVPRelease.HashBlock.Boundary.negative_product
#print axioms CVPRelease.HashBlock.Boundary.singleton_placed
#print axioms CVPRelease.HashBlock.Boundary.asymmetric_runs
