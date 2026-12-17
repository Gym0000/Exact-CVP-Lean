import ExactCVP.ReleaseGridArgsStream
import ExactCVP.ReleaseGridArgsHandoff

/-!
# Boundary executions of the two real fragments

The large schedule cases use exact execution lemmas, so the proofs do
not unroll either the enormous movement list or the power loops.
-/

namespace CVPRelease.GridArgs

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun)
open Spec (Basis Coeff)
open CVP.Parameters (Schedule hot cold labels table)


namespace Boundary
variable {m n H o : ℕ} {c : Schedule} {s : Memory}

/-- Both loops exit immediately. Even here the solver has one width,
one direct action, one deterministic zero and 128 heated trials. -/
theorem zero_rank (A : Basis m 0) (hq : 0 < c.q) (h : Input c 0 (height A) o s) :
    height A = 0 ∧
    ∃ v, ExactRun (account c 0 (height A)) text s v 32 writes ∧ Physical A c o s v ∧
      v 120 = 0 ∧ v 121 = 0 ∧ v 122 = 0 ∧ v 123 = 0 ∧ v 124 = 0 ∧
      v 125 = 128 ∧ v 126 = 192 ∧ v 127 = 1925185536 ∧ v 105 = 1925185536 ∧
      coldRows 0 v = hotRows 0 v ∧
      ∀ t search, (GridOrder.turns A t c (hotRows 0 v) search).length = 130 := by
  obtain ⟨v, path, out⟩ := physical_exact hq h
  have level : height A = 0 := by simp [height, Moves.height]
  have zero : hot c 0 = 0 := Nat.zero_div _
  have lab : labels c 0 = 0 := by rw [labels, zero]
  have small : cold c 0 = 0 := by rw [cold, lab]
  have digits : Moves.repetitions 0 0 4 = 1925185536 := by decide +kernel
  have full := out.result.input.total
  have ctr := out.result.counters
  have short := ctr.shorter
  have trials := ctr.trials
  rw [level, zero, digits] at full
  rw [level, small, digits] at short
  rw [pair_count, lab] at trials
  rw [ticks, shift, zero, small, lab] at path
  refine ⟨level, v, path, out, by rw [ctr.upper, zero]; rfl, by rw [ctr.lower, small]; rfl,
    by rw [ctr.tags, lab]; rfl, ctr.hotTable, by rw [ctr.coldTable, lab]; rfl,
    trials, ctr.forest, short, full, by rw [coldRows, hotRows, short, full], ?_⟩
  intro t search
  have scales : (GridSolve.positions A 0).length = 1 := by
    have all : GridSolve.allowed A 0 = fun _ => true := by
      funext q
      simp [GridSolve.allowed]
    simp [GridSolve.positions, all, GridSolve.widths, Grid.squares,
      Grid.matrixGrid_length]
  rw [GridOrder.shape, zero, small, scales, pair_count, lab]
  decide

/-- The input divisor may be arbitrarily wide. When it exceeds n the
cold prefix is the whole stream and no loop makes a positive test. -/
theorem below_divisor (lt : n < c.q) (h : Input c n H o s) :
    ∃ v, ExactRun (account c n H) text s v 32 writes ∧ Result c n H o v ∧
      v 120 = 0 ∧ v 121 = 0 ∧ v 122 = 0 ∧ v 124 = (n : ℤ) ∧
      v 125 = 128 ∧ v 127 = s 105 ∧ coldRows n v = hotRows n v := by
  have a : hot c n = 0 := Nat.div_eq_of_lt lt
  have b : labels c n = 0 := by rw [labels, a]
  have d : cold c n = 0 := by rw [cold, b]
  obtain ⟨v, path, out⟩ := execution h
  rw [ticks, shift, a, b, d] at path
  have ctr := out.counters
  have equal : v 127 = v 105 := by rw [ctr.shorter, out.input.total, a, d]
  refine ⟨v, path, out, by rw [ctr.upper, a]; rfl, by rw [ctr.lower, d]; rfl,
    by rw [ctr.tags, b]; rfl, by rw [ctr.coldTable, b, Nat.sub_zero], ?_,
    equal.trans (path.frame 105 (by decide)), by rw [coldRows, hotRows, equal]⟩
  rw [ctr.trials, pair_count, b]
  rfl

/-- The first nonzero label count exercises both positive guards.
The actual saved trial multiplicity is twice the zero-label value. -/
theorem first_label (h : Input ⟨1,1⟩ 100000 H o s) :
    ∃ v, ExactRun (account ⟨1,1⟩ 100000 H) text s v 66000037 writes ∧
      v 120 = 100000 ∧ v 121 = 0 ∧ v 122 = 1 ∧ v 123 = 59000 ∧ v 124 = 99999 ∧
      v 125 = 256 ∧ v 126 = 3200192 ∧ v 127 = (Moves.repetitions H 0 4 : ℤ) := by
  obtain ⟨v, path, out⟩ := execution h
  rw [show ticks ⟨1,1⟩ 100000 = 66000037 by decide +kernel] at path
  have ctr := out.counters
  exact ⟨v, path, ctr.upper, ctr.lower, ctr.tags, ctr.hotTable, ctr.coldTable, ctr.trials,
    ctr.forest, ctr.shorter⟩

/-- At the second floor threshold one nonzero cold level must survive
the division. The shift is smaller by 132 than at a zero cold level. -/
theorem first_cold (h : Input ⟨1,1⟩ 10000000000 H o s) :
    ∃ v, ExactRun (account ⟨1,1⟩ 10000000000 H) text s v 6600000499372 writes ∧
      v 120 = 10000000000 ∧ v 121 = 1 ∧ v 122 = 100000 ∧
      v 127 = (Moves.repetitions H 1 4 : ℤ) ∧ v 105 = s 105 := by
  obtain ⟨v, path, out⟩ := execution h
  rw [show ticks ⟨1,1⟩ 10000000000 = 6600000499372 by decide +kernel] at path
  have ctr := out.counters
  exact ⟨v, path, ctr.upper, ctr.lower, ctr.tags, ctr.shorter, path.frame 105 (by decide)⟩

/-- A common factor is deliberately retained. The output is 12/8. -/
theorem unreduced (tags : s 122 = 2) (num : s 132 = 6) (den : s 133 = 8) :
    Runs (window (toleranceWidth 200000 3 4)) toleranceText s 3 toleranceWrites
      (fun v => v 134 = 12 ∧ v 135 = 8 ∧ ratioAt v 134 = 3/2 ∧
        v 132 = 6 ∧ v 133 = 8 ∧ High s v) := by
  have call := tolerance_runs (c := ⟨1,1⟩) (n := 200000) (x := 6) (y := 8)
    tags ⟨num, den⟩ (by decide) (by decide)
  apply call.result
  intro v fr out
  have a : v 134 = 12 := out.target.1
  have b : v 135 = 8 := out.target.2
  exact ⟨a, b, by rw [ratioAt_eq]; change (v 134 : ℚ) / (v 135 : ℚ) = _; rw [a,b]; norm_num,
    out.source.1, out.source.2, tolerance_high fr⟩

theorem zero_margin (tags : s 122 = 0) (num : s 132 = 6) (den : s 133 = 8) :
    Runs (window (toleranceWidth 1 3 4)) toleranceText s 3 toleranceWrites
      (fun v => v 134 = 0 ∧ v 135 = 8 ∧ ratioAt v 134 = 0) := by
  have call := tolerance_runs (c := ⟨1,1⟩) (n := 1) (x := 6) (y := 8)
    tags ⟨num, den⟩ (by decide) (by decide)
  apply call.result
  intro v _ out
  have a : v 134 = 0 := out.target.1
  exact ⟨a, out.target.2, by simp [ratioAt_eq, a]⟩

end Boundary

#print axioms Boundary.zero_rank
#print axioms Boundary.below_divisor
#print axioms Boundary.first_label
#print axioms Boundary.first_cold
#print axioms Boundary.unreduced
#print axioms Boundary.zero_margin

end CVPRelease.GridArgs
