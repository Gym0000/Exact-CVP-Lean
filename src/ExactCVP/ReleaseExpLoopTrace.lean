import ExactCVP.ReleaseExpLoopSpace
import ExactCVP.ReleaseExpLoopCost

/-!
# Physical loop heads and peak memory

The first test is six steps after entry. The next test is ten steps
later in the same image, with the four fields updated in place.
-/

namespace CVPRelease.ExpLoop

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open Series

variable {W : Window} {P : Program} {s entry z : State} {u v : ℤ} {k h i j w b L : ℕ}

theorem next_head (room : 256 < W.hi) (wide : max w b ≤ (W.env 0).width)
    (hu : 0 ≤ u) (hv : 0 < v) (size : InputBits w u v k h) (bound : SeriesBound b u v k)
    (start : Head u v k h i (j+1) s.mem) (budget : Budget entry (max w b) s)
    (live : s.halted = false) (code : At P s.pc (fragment ctl (lowered loopText) s.pc)) :
    ∃ z, run P 10 s = PMF.pure z ∧ z.pc = s.pc ∧ z.halted = false ∧
      Head u v k h (i+1) j z.mem ∧ Budget entry (max w b) z ∧
      z.time = s.time + iterationCharge s.pc u v k i := by
  change At P s.pc (fragment ctl (.whilePos 26 (lowered (block stepOps))) s.pc) at code
  obtain ⟨test, _, body, back⟩ := code.whileParts
  let t := testState 26 (s.pc+3) s
  have on : 0 < s.mem 26 := by rw [start.remaining]; omega
  have pc : t.pc = s.pc+3 := by simp [t, testState_pc, on]
  have atBody : At P t.pc (fragment ctl (lowered (block stepOps)) t.pc) := pc.symm ▸ body
  have path := step_exact room wide hu hv size bound start
  obtain ⟨q, ret⟩ := Exact.placed (s := t) path rfl atBody le_rfl
  have atBack : At P q.pc [.const ctl 1, .jmpPos ctl s.pc] := by
    rw [ret.pc, pc]
    exact back
  have small : Budget entry (max w b) q :=
    (budget.test 26 (s.pc+3)).block_run (step_small start hu hv size bound)
      rfl rfl atBody ret.span.run
  refine ⟨transfer ctl s.pc q, ?_, transfer_pc .., rfl, ret.value.control,
    small.jump (by have := input_width size; omega) _, ?_⟩
  · have front : run P 1 s = PMF.pure t := test_run live test
    rw [show 10 = 1+7+2 by rfl, run_add, run_add P 1, front, PMF.pure_bind,
      ret.span.run, PMF.pure_bind]
    exact run_transfer P _ _ _ ret.live atBack
  · have time := body_charge (s := t) start rfl atBody ret.span.run
    have count : k - i = j + 1 := by have := start.total; omega
    rw [transfer_charge, time, show t.time = _ from test_charge s, start.remaining,
      iterationCharge, count]
    simp only [Nat.add_assoc]
    rfl

/-- Exact state at the i-th guard, including the last failed guard. -/
theorem head_at (room : 256 < W.hi) (wide : max w b ≤ (W.env 0).width)
    (x : Inputs s.mem u v k h) (hu : 0 ≤ u) (hv : 0 < v) (size : InputBits w u v k h)
    (bound : SeriesBound b u v k) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered sumText) s.pc)) (hi : i ≤ k) :
    ∃ q, run P (6+10*i) s = PMF.pure q ∧ q.pc = s.pc+6 ∧ q.halted = false ∧
      Head u v k h i (k-i) q.mem ∧ Budget s (max w b) q ∧
      q.time = s.time + headCharge s.pc u v k i := by
  induction i with
  | zero =>
    have initial := init_exact room ((le_max_left w b).trans wide) x size
    obtain ⟨q, ret⟩ := initial.placed live code.first le_rfl
    have small : Budget s w q :=
      (Budget.start s w).block_run (init_small x size) rfl live code.first ret.span.run
    refine ⟨q, ret.span.run, ret.pc, ret.live, ret.value, small.mono (le_max_left ..), ?_⟩
    rw [init_charge x live code.first ret.span.run]
    simp [headCharge]
  | succ i ih =>
    obtain ⟨q, path, pc, running, start, mem, cost⟩ := ih (by omega)
    have atLoop : At P q.pc (fragment ctl (lowered loopText) q.pc) := by
      rw [pc]
      exact code.second
    rw [show k-i = k-(i+1)+1 by omega] at start
    obtain ⟨z, one, same, ok, next, small, stepTime⟩ :=
      next_head room wide hu hv size bound start mem running atLoop
    refine ⟨z, ?_, same.trans pc, ok, next, small, ?_⟩
    · rw [show 6+10*(i+1) = 6+10*i+10 by omega, run_add, path, PMF.pure_bind]
      exact one
    · rw [stepTime, pc, cost]
      simp only [headCharge, Finset.sum_range_succ, Nat.add_assoc]

theorem sum_budget (room : 256 < W.hi) (wide : max w b ≤ (W.env 0).width)
    (x : Inputs s.mem u v k h) (hu : 0 ≤ u) (hv : 0 < v) (size : InputBits w u v k h)
    (bound : SeriesBound b u v k) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered sumText) s.pc))
    (path : run P (sumTicks k) s = PMF.pure z) :
    Budget s (max w b) z ∧ z.time = s.time + sumCharge s.pc u v k := by
  obtain ⟨q, front, pc, running, last, small, cost⟩ :=
    head_at room wide x hu hv size bound live code (le_refl k)
  have atLoop : At P q.pc (fragment ctl (.whilePos 26 (lowered (block stepOps))) q.pc) := by
    rw [pc]
    exact code.second
  obtain ⟨test, exitCode, _, _⟩ := atLoop.whileParts
  let t := testState 26 (q.pc+3) q
  have off : ¬ 0 < q.mem 26 := by rw [last.remaining]; omega
  have testPC : t.pc = q.pc+1 := by simp [t, testState_pc, off]
  let target := q.pc + (lowered (block stepOps)).size + 5
  have exitAt : At P t.pc [.const ctl 1, .jmpPos ctl target] := testPC.symm ▸ exitCode
  have testPath : run P 1 q = PMF.pure t := test_run running test
  rw [show sumTicks k = 6+10*k+1+2 by unfold sumTicks; omega, run_add, run_add P (6+10*k),
    front, PMF.pure_bind, testPath, PMF.pure_bind, run_transfer P ctl target t rfl exitAt] at path
  rw [same_state path.symm]
  refine ⟨(small.test _ _).jump (by have := input_width size; omega) _, ?_⟩
  have goalPC : target = s.pc+18 := by unfold target; rw [pc]; rfl
  rw [transfer_charge, goalPC, show t.time = _ from test_charge q, cost, pc, last.remaining,
    Nat.sub_self, show bits ((0 : ℕ) : ℤ) = 0 from rfl, Nat.add_zero, sumCharge]
  simp only [Nat.add_assoc]

/-- The machine peak stays within the initial allocation plus eight charged
cells. No bound on the initial scratch values or initial counters is used. -/
theorem placed_space (room : 256 < W.hi) (wide : w + b + 1 ≤ (W.env 0).width)
    (x : Inputs s.mem u v k h) (hu : 0 ≤ u) (hv : 0 < v) (size : InputBits w u v k h)
    (bound : SeriesBound b u v k) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered text) s.pc)) (limit : s.pc + 22 ≤ L) :
    ∃ z, Return W L P s z text (ticks k) writes (Result u v k h) ∧
      z.peak ≤ max s.peak (space s.mem + 8 * (w+b+11)) ∧
      z.time = s.time + totalCharge s.pc u v k h := by
  obtain ⟨q, z, first, last, full, cost⟩ := placed room wide x hu hv size bound live code limit
  obtain ⟨small, sumTime⟩ := sum_budget room (by omega : max w b ≤ (W.env 0).width)
    x hu hv size bound live code.first first.span.run
  have atRound : At P q.pc (fragment ctl (lowered roundText) q.pc) := by
    rw [first.pc]
    exact code.second
  have ok := round_small first.value.inputs.dyadic size.dyadic first.value.fields (bound k le_rfl)
  have final : Budget s (w+b+1) z :=
    (small.mono (by omega : max w b ≤ w+b+1)).block_run ok roundText_clean
      first.live atRound last.span.run
  exact ⟨z, full, final.peak, by rw [cost, sumTime, totalCharge, Nat.add_assoc]⟩

end CVPRelease.ExpLoop
