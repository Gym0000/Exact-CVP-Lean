import ExactCVP.ReleaseClipRAMEmpty
import ExactCVP.ReleaseClipRAMDenom

/-! # Tests on physical memory with arbitrary initial scratch and target contents -/

namespace CVPRelease.ClipRAM

open LinftySVP.Algorithm (bits addressBits Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun)

namespace Test

noncomputable def half : Spec.Basis 1 2 := Matrix.of fun _ _ => 1/2
noncomputable def third : Fin 1 → ℚ := fun _ => 1/3
def X : IntTable 1 2 := fun _ _ => 6

theorem denominators : Twice.inputDen half third = 12 ∧ Twice.inputDen half 0 = 4 := by
  simp [Twice.inputDen_eq, CVPBase.Distance.denominator, half, third]

theorem scaled : Scaled half X 12 := by
  refine ⟨by decide, fun i j => ?_⟩
  norm_num [X, half]

def coeff (a c : ℤ) : Spec.Coeff 2 := ![-a,a+c]

theorem cancellation (a c : ℤ) :
    ScoreRAM.score X 0 (coeff a c) = (6*c)^2 := by
  simp [ScoreRAM.score, ScoreRAM.square, ScoreRAM.dot, X, coeff, Fin.sum_univ_two]
  ring

/-- A huge magnitude can cancel to an exact boundary point. The other
coordinate changes by one for the strict rejection test. -/
theorem fit (N : ℕ) {c : ℤ} (hc : bits c ≤ 3) :
    Fits (N+4) (coeff (2^N) c) := by
  have h := radius_bits N
  intro i
  fin_cases i
  · change (-(2:ℤ)^N).natAbs.size ≤ _
    rw [Int.natAbs_neg]
    exact h.trans (by omega)
  · exact (LinftySVP.Algorithm.bits_add_bound _ _ (L := N+3)
      (h.trans (by omega)) (hc.trans (by omega)))

theorem layout (w : ℕ) : Layout (window 263 w 1 2 1) 258 260 261 1 2 :=
  ⟨⟨by decide, by decide, by decide, by change 260 ≤ 263; decide,
    by change 261 ≤ 263; decide, le_rfl⟩,
    apart_disjoint (.inl (by decide)), apart_disjoint (.inl (by decide)),
    apart_disjoint (.inl (by decide))⟩

noncomputable def entry (s : Memory) (a c : ℤ) : Memory :=
  let data := (((s.update 258 6).update 259 6).update 261 (-a)).update 262 (a+c)
  let args := (((data.update 210 1).update 211 2).update 212 258).update 213 260
  ((args.update 214 261).update 217 12).update 218 1

theorem input (s : Memory) (a c : ℤ) : Input 258 260 261 1 12 X (coeff a c) (entry s a c) := by
  refine ⟨⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩, ?_, ?_⟩
  all_goals try first
    | (intro i j; fin_cases i; fin_cases j)
    | (intro i; fin_cases i)
  all_goals norm_num [entry, Finsupp.update_apply, X, coeff]

theorem bounds (N : ℕ) : FitsTable (N+4) X ∧ bits (12:ℤ) ≤ N+4 := by
  have h : 4 ≤ N+4 := by omega
  exact ⟨fun _ _ => (show bits (6:ℤ) ≤ 4 by decide).trans h, (show bits (12:ℤ) ≤ 4 by decide).trans h⟩

theorem equality (s : Memory) (N : ℕ) :
    Runs (window 263 (N+4) 1 2 1) clipText (entry s (2^N) 4) 75 (writes 260 261 1 2) (fun y =>
      y 220 = 576 ∧ y 221 = 576 ∧ y 222 = 0 ∧ y 260 = 0 ∧
      y 261 = -(2:ℤ)^N ∧ y 262 = 2^N+4 ∧ y 259 = 6 ∧ y 263 = s 263) := by
  obtain ⟨a, path, out⟩ := clip_exact (layout (N+4)) (input s (2^N) 4) scaled (bounds N).1
    (fit N (by decide)) (bounds N).2 (window_wide ..)
  have yes : Moves.inside half 1 (coeff (2^N) 4) = true :=
    (scaled.le_iff ..).mp (by rw [cancellation]; decide)
  rw [yes] at path
  have val : a 220 = 576 := out.score.trans ((cancellation ..).trans (by decide))
  have lim : a 221 = 576 := out.init.limit.trans (by decide)
  have row := out.output
  rw [Moves.clip, ite_eq_left yes] at row
  refine path.runs ⟨val, lim, by rw [out.diff, val, lim]; decide, out.init.target 0, row 0, row 1,
    out.matrix 0 1, ?_⟩
  rw [path.frame 263 (by decide)]
  simp [entry, Finsupp.update_apply]

theorem rejected (s : Memory) (N : ℕ) :
    Runs (window 263 (N+4) 1 2 1) clipText (entry s (2^N) 5) 92 (writes 260 261 1 2) (fun y =>
      y 220 = 900 ∧ y 221 = 576 ∧ y 222 = 324 ∧ y 260 = 0 ∧
      y 261 = 0 ∧ y 262 = 0 ∧ y 258 = 6 ∧ y 257 = s 257) := by
  obtain ⟨a, path, out⟩ := clip_exact (layout (N+4)) (input s (2^N) 5) scaled (bounds N).1
    (fit N (by decide)) (bounds N).2 (window_wide ..)
  have no : Moves.inside half 1 (coeff (2^N) 5) ≠ true := by
    rw [ne_eq, ← scaled.le_iff, cancellation]
    decide
  rw [Bool.eq_false_iff.mpr no] at path
  have val : a 220 = 900 := out.score.trans ((cancellation ..).trans (by decide))
  have lim : a 221 = 576 := out.init.limit.trans (by decide)
  have row := out.output
  rw [Moves.clip, ite_eq_right no] at row
  refine path.runs ⟨val, lim, by rw [out.diff, val, lim]; decide, out.init.target 0, row 0, row 1,
    out.matrix 0 0, ?_⟩
  rw [path.frame 257 (by decide)]
  simp [entry, Finsupp.update_apply]

end Test

#print axioms Test.denominators
#print axioms Test.bounds
#print axioms Test.scaled
#print axioms Test.cancellation
#print axioms Test.fit
#print axioms Test.input
#print axioms Test.layout
#print axioms Test.equality
#print axioms Test.rejected

end CVPRelease.ClipRAM
