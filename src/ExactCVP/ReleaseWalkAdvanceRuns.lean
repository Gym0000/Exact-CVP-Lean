import ExactCVP.ReleaseWalkAdvanceCommit

/-!
# Reconstruction of the signed test and the complete returning block

The addition chain is evaluated in memory. Only the padded side and
the newly written ordinal are inputs to the formula for the test.
-/

namespace CVPRelease.WalkAdvance

open WalkState CVP.Checks.AVW.HighBits
open LinftySVP.Algorithm (Memory bits bits_add_bound bits_sub_bound bits_mul_bound)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {h P : ℕ} {s t : State} {m : Memory} {b : Bool}

theorem test_safe (v : t.Valid h) (a : GoalAt t h P m) :
    safeBlock (window h P) testOps m := by
  obtain ⟨side, _, _, _, _, _, _, idx, _, _, _, three⟩ := a
  have wp : bits (m 211) ≤ P.log2 + 1 := by rw [side]; exact side_bits _
  have wi : bits (m 247) ≤ 3 := by
    rw [idx]
    exact (Nat.size_le_size v.index).trans (by decide)
  have w3 : bits (m 21) ≤ 2 := by rw [three]; decide
  have w2 : bits (2:ℤ) ≤ 3 := by decide
  have sq := bits_mul_bound (m 211) (m 211)
  have fourth := bits_mul_bound (m 211 * m 211) (m 211 * m 211)
  let fifth := m 211 * m 211 * (m 211 * m 211) * m 211
  have wf : bits fifth ≤ 5 * (P.log2 + 1) := by
    have := bits_mul_bound (m 211 * m 211 * (m 211 * m 211)) (m 211)
    unfold fifth
    omega
  have wh : bits (fifth * fifth) ≤ width h P := by
    have := bits_mul_bound fifth fifth
    unfold width
    omega
  have sub := bits_sub_bound _ _ wh (w3.trans ((by decide : 2 ≤ 15).trans (width_min h P)))
  have inc := bits_add_bound _ _ wi w2
  have div := bits_div (m 247 + 2) (m 21)
  have prod := bits_mul_bound ((m 247 + 2) / m 21) (fifth * fifth - m 21)
  have bound : 10 * (P.log2 + 1) ≤ width h P := by unfold width; omega
  unfold fifth at wf wh sub prod
  simp [testOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
    operands, memoryAddresses, Finsupp.update_apply, window_hi, operand_width]
  omega

/-- Register 34 witnesses the multiplication chain in addition to the
eleven exact fields of the next cursor. -/
def Result (t : State) (h P : ℕ) (m : Memory) : Prop :=
  t.At h P m ∧ m 34 = blocks P

theorem test_checked (v : t.Valid h) (a : GoalAt t h P m) :
    Checked h P testOps m (Result t h P) := by
  refine ⟨test_safe v a, ?_, ?_⟩
  · simp [testOps, writesIn, Named.Op.lower, Op.writeAddress, mem_writes]
  obtain ⟨side, ht, level, scale, goal, old, child, idx, seen, best, phase, three⟩ := a
  have power := tenth_power P
  dsimp only at power
  refine ⟨?_, ?_⟩
  · constructor <;>
      simp [testOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, ht, level,
        scale, goal, old, child, idx, seen, best, phase, side, three, power, test_formula P v.index]
  · simp [testOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, side, power]

/-- Safety and exact evaluation with no initialization precondition on
the temporary registers. -/
theorem checked (hp : 2 ≤ P) (side : m 211 = P) (a : s.At h P m)
    (v : s.Valid h) (live : s.phase = .ask) (bit : m 229 = Verdict.word b) :
    Checked h P ops m (Result (s.step b) h P) := by
  have u := update live b
  have next := v.step b
  unfold ops
  apply (mark_checked hp side v a bit).append
  intro _ marks
  apply (save_checked hp v marks).append
  intro _ best
  apply (select_checked hp v best).append
  intro _ select
  apply (phase_checked hp v select u).append
  intro _ phase
  apply (level_checked hp v phase u).append
  intro _ level
  apply (goal_checked hp v next level u).append
  intro _ goal
  exact test_checked next goal

/-- One deterministic post-vote transition on the resident ABI. -/
theorem runs (hp : 2 ≤ P) (side : m 211 = P) (a : s.At h P m)
    (v : s.Valid h) (live : s.phase = .ask) (bit : m 229 = Verdict.word b) :
    Runs (window h P) text m ticks writes ((s.step b).At h P) := by
  have path := checked hp side a v live bit
  rw [← length_ops]
  exact Runs.block ops path.safe path.targets path.result.1

/-- The successor can instead be identified solely from the entry memory. -/
theorem dispatch_runs (hp : 2 ≤ P) (side : m 211 = P) (a : s.At h P m)
    (v : s.Valid h) (live : s.phase = .ask) (bit : m 229 = Verdict.word b) :
    Runs (window h P) text m ticks writes ((dispatch m).At h P) := by
  rw [a.dispatch bit]
  exact runs hp side a v live bit

#print axioms test_checked
#print axioms checked
#print axioms runs
#print axioms dispatch_runs

end CVPRelease.WalkAdvance
