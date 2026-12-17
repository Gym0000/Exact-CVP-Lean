import ExactCVP.ReleaseCutGramClient

/-!
# Endpoints and signed execution tests

The zero cut needs only copy width and no rank hypothesis. At the full
cut the original Gram result is obtained with one extra tick per pivot.
The strict cut test distinguishes the two loop counters.
-/

namespace CVPRelease.CutGram

open LinftySVP.Algorithm (Memory bits)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Column Data)
open GramRAM

variable {W : Window} {p q m n w : ℕ} {x : Memory} {A : Data m n} {t : Column m}

/-- No pivot means one copy and one failed test. Even register 217
is outside the write set in this case. -/
theorem zero_cut (lay : GramLayout W p q m n) (input : CutInput p q A t 0 x)
    (small : Small w A t) (width : w ≤ (W.env 0).width) :
    Runs W cutText x (8*((n+1)*m)+9) (copyWrites p m n) (fun u =>
      Snapshot p q A t (GramCore.run A t 0) 0 u ∧ u 214 = 1 ∧
      Packed u p A t ∧ u 216 = (n : ℤ) ∧ u 217 = 0 ∧ u ctl = 1) := by
  obtain ⟨a, init, start, num⟩ := init_exact lay input small width
  have zero : a 217 = 0 := num
  have off : ¬ 0 < a 217 := by omega
  have word : bits (a 217) ≤ (W.env 0).width := by rw [zero]; exact Nat.zero_le _
  have hc : ctl ∈ copyWrites p m n := Finset.mem_union_left _
    (mem_copyLocal.mpr (.inr (.inr (.inr (.inr rfl)))))
  have last : Edge.ExactRun W loopText a (a.update ctl 1) 3 (copyWrites p m n) :=
    ⟨Steps.whileDone (r := 217) off lay.room word, (SameOutside.refl _ a).update hc 1,
      prefixIn_whileDone (r := 217) off hc⟩
  have result := start.control lay
  rw [← zero_ticks]
  exact (init.seq last).runs ⟨result, result.denom, result.ys, result.count,
    by simp [show ctl = 256 from rfl, Finsupp.update_apply, zero], by simp⟩

/-- Both dimensions may vanish and the empty arrays may coincide. -/
theorem empty {A : Data 0 0} {t : Column 0}
    (input : CutInput 258 258 A t 0 x) :
    Runs (window 258 258 0 0 0) cutText x 9 (copyWrites 258 0 0)
      (fun u => u 214 = 1 ∧ u 216 = 0 ∧ u 217 = 0 ∧ u 258 = x 258) := by
  have lay : GramLayout (window 258 258 0 0 0) 258 258 0 0 :=
    layout _ (by decide) (by decide) (by simp [rg])
  have small : Small 0 A t := ⟨fun j => Fin.elim0 j, fun a => Fin.elim0 a⟩
  apply (zero_cut lay input small (Nat.zero_le _)).result
  rintro u fr ⟨_, one, _, left, count, _⟩
  exact ⟨one, left, count, fr _ (by decide)⟩

theorem full_cut (lay : GramLayout W p q m n) (input : CutInput p q A t n x)
    (ind : LinearIndependent ℚ (GramCore.basis A).col) (small : Small w A t)
    (wide : 3*GramActual.field m n w ≤ W.width) :
    Runs W cutText x (fullTicks m n+n) (writes p m n) (fun u =>
      GramActual.Computed p q w A t u ∧ u 216 = 0 ∧ u 217 = 0) := by
  rw [← full_ticks]
  apply (cut_runs lay input le_rfl ind small wide).result
  intro u _ h
  exact ⟨⟨h.final, h.magnitude, h.control⟩, by simpa using h.final.count, h.exhausted⟩

private theorem example_rank : LinearIndependent ℚ (GramCore.basis exampleA).col := by
  rw [CVPBase.linearIndependent_iff_gsLengthSq_pos]
  intro j
  rw [← RationalChart.Exact.lengthSq_eq]
  fin_cases j <;> decide

private theorem example_ready (x : Memory) (k : ℕ) :
    CutInput 264 258 exampleA exampleTarget k ((exampleMem x).update 217 (k : ℤ)) :=
  with_count example_layout.qLow (example_input x) k

/-- The second residual and the target are both changed, although the
caller asked for just one visit. The arrays abut, with arbitrary old
destination and scratch. The word immediately after the output survives. -/
theorem one_of_two (x : Memory) :
    Runs (window 264 258 2 2 2) cutText ((exampleMem x).update 217 1) 228 (writes 264 2 2)
      (fun u => u 211 = 266 ∧ u 212 = 260 ∧ u 214 = 2 ∧ u 216 = 1 ∧ u 217 = 0 ∧
        u 264 = 1 ∧ u 265 = -1 ∧ u 266 = 3 ∧ u 267 = 3 ∧
        u 268 = -1 ∧ u 269 = -1 ∧ u 263 = -3 ∧ u 270 = x 270) := by
  have lay := layout 2 example_layout.pLow example_layout.qLow example_layout.sep
  apply (cut_runs lay (example_ready x 1) (by decide) example_rank example_fits le_rfl).result
  intro u fr h
  obtain ⟨d, cols, tgt, pivot, src, left, zero, orig⟩ := h.toStopped.read
  refine ⟨pivot, src, d.trans ?_, left, zero, (cols 0 0).trans ?_, (cols 0 1).trans ?_,
    (cols 1 0).trans ?_, (cols 1 1).trans ?_, (tgt 0).trans ?_, (tgt 1).trans ?_,
    orig.target 1, (fr 270 ?_).trans ?_⟩
  all_goals first | decide | simp [exampleMem, Finsupp.update_apply]

/-- The same image with the count changed to two. Register 216 now
also reaches zero and the final target is zero. -/
theorem both_of_two (x : Memory) :
    Runs (window 264 258 2 2 2) cutText ((exampleMem x).update 217 2) 336 (writes 264 2 2)
      (fun u => u 211 = 268 ∧ u 212 = 262 ∧ u 214 = 9 ∧ u 216 = 0 ∧ u 217 = 0 ∧
        u 264 = 1 ∧ u 265 = -1 ∧ u 266 = 3 ∧ u 267 = 3 ∧ u 268 = 0 ∧ u 269 = 0) := by
  have lay := layout 2 example_layout.pLow example_layout.qLow example_layout.sep
  apply (full_cut lay (example_ready x 2) example_rank example_fits le_rfl).result
  rintro u _ ⟨done, left, count⟩
  have h := done.exactTable
  refine ⟨h.pivot, h.original, h.denom.trans ?_, left, count, (h.ys.col 0 0).trans ?_,
    (h.ys.col 0 1).trans ?_, (h.ys.col 1 0).trans ?_, (h.ys.col 1 1).trans ?_,
    (h.ys.target 0).trans ?_, (h.ys.target 1).trans ?_⟩ <;> decide

#print axioms zero_cut
#print axioms empty
#print axioms full_cut
#print axioms one_of_two
#print axioms both_of_two
end CVPRelease.CutGram
