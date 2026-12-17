import ExactCVP.ReleaseSpineLawBoundary

/-!
# A signed seed, a zero cut, then two positive cuts

The supplied rank-two fixture visits offsets 0, 0, 1. We check the two
different selection scales and both conditional emissions against the
returned memory. The state and memory witnesses are the actual ones
from the placed spine.
-/

namespace CVPRelease.SpineLaw

open CVPBase (gsLengthSq)
open Spine (Frame plan)
open Projector (Problem)
open RecPlan (fair)

open LinftySVP.Algorithm (Memory Program State run)
open SpineRAM (front pivot bottom small middle large seed readBackwards)
open WindowStep (testA testData testC test_lengths)

/-- Two emissions in reverse order, keeping the very child list passed
to the second emission. -/
theorem three_joint {p n : ℕ} (A : Spec.Basis p n) (t : Fin p → ℚ) (b : ℕ)
    (f g h : Frame n) :
    joint fair A t b [h,g,f] =
      (kernel fair A t b g h terminal).bind fun ys =>
        (kernel fair A t b f g ys).map fun zs => [zs, ys, terminal] := by
  rw [show [h,g,f] = [f,g,h].reverse from rfl, joint_bind, joint_bind]
  have base : joint fair A t b [h].reverse = PMF.pure [terminal] := rfl
  rw [base, PMF.pure_bind, PMF.bind_map]
  rfl

theorem three_scales :
    front.cut = 0 ∧ pivot.cols = 2 ∧ bottom.cols = 1 ∧ bottom.remaining = 0 ∧
    goalSq front = Pick.fraction 1 65536 ∧ goalSq pivot = 4398046511104 ∧
    confidence 2 = 8 ∧ (ForestArgs.emitArgs 2 1 1 257).reps = 352 ∧
    (ForestArgs.emitArgs 2 2 1 257).reps = 384 ∧
    Cover.repetitions 2 (Regime.pad 2) 6 = 320 := by decide

theorem three_conditional (t : Fin 2 → ℚ) (b : ℕ) :
    let D : Problem 2 := ⟨2, testA, t⟩
    joint fair testA t b [bottom,pivot,front] =
      (invoke fair 2 b large 4398046511104 (D.cut 1) terminal).bind fun ys =>
        (invoke fair 2 b middle (Pick.fraction 1 65536) D ys).map fun zs =>
          [zs, ys, terminal] := by
  intro D
  have tr := Spine.plan_trace le_rfl (CVPBase.gsLengthSq_nonneg testA) (by decide : 0 < small)
  have eq : plan (gsLengthSq testA) small 2 = [front,pivot,bottom] := by
    rw [test_lengths, SpineRAM.three_plan]
  rw [eq] at tr
  have cp := tr.context pivot (by simp)
  have cb := tr.context bottom (by simp)
  have dp : atFrame testA t pivot = D := Problem.cut_zero D
  have goals := three_scales.2.2.2.2
  rw [three_joint, kernel_eq fair cp, kernel_eq fair cb, dp, goals.1, goals.2.1]
  rfl

/-- Run on arbitrary dirty memory. The empty intermediate table can be
observed jointly with the empty output and the singleton terminal. -/
theorem three_physical (dirty : Memory) (after : Program) (b : ℕ) :
    let t : Fin 2 → ℚ := fun _ => -2
    let D : Problem 2 := ⟨2, testA, t⟩
    let P := SpineRAM.fixtureHost after
    ∃ entry z : State, entry.pc = 7 ∧ run P 2717 entry = PMF.pure z ∧
      SpineRAM.Placed 257 268 testData small testC seed P entry z 237 ∧
      readBackwards 2 z.mem = [bottom,pivot,front] ∧
      Agreement testA t small b (readBackwards 2 z.mem) ∧
      [[], [], terminal] ∈ (joint fair testA t b (readBackwards 2 z.mem)).support ∧
      joint fair testA t b (readBackwards 2 z.mem) =
        ((invoke fair 2 b large 4398046511104 (D.cut 1) terminal).bind fun ys =>
          (invoke fair 2 b middle (Pick.fraction 1 65536) D ys).map fun zs =>
            [zs, ys, terminal]) := by
  intro t D P
  obtain ⟨entry, z, pc, _, _, _, _, _, _, exec, _, _, _, _, _, _, _, back, placed⟩ :=
    SpineRAM.zero_cut dirty after
  have out := placed.proof.output
  rw [← test_lengths] at out
  have ok := output out (by decide) SpineRAM.seed_value t b
  refine ⟨entry, z, pc, exec, placed, back, ok, ?_, ?_⟩
  · have tr := ok.trace
    rw [back] at tr ⊢
    exact empty_history tr t b
  · rw [back]
    exact three_conditional t b

#print axioms three_joint
#print axioms three_scales
#print axioms three_conditional
#print axioms three_physical

end CVPRelease.SpineLaw
