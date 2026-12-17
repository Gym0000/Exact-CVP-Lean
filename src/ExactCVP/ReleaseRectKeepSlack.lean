import ExactCVP.ReleaseRectKeepClock

/-!
# Paying for the third index even at zero stride

The setup charge uses a sum of address bit lengths. Its actual operand
window uses the maximum. The resulting difference pays for reading the
third index once more without introducing a separate count term in
the final time bound.
-/
namespace CVPRelease.RectKeep

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RectSetup (Bank Raw Space Ports Payload rowWidth coeffWidth)
open RecoverRows (Answer)
open CVPRelease.Flow
open CVP.Parameters (Schedule Fits)
open CVP.Parameters renaming block → exponent

variable {p : Bank} {n a b c d q : ℕ} {m u : Memory} {W : Window}
  {C : Twice.Cleared d n} {D : RecoverRows.Arrays n a b q}
  {R : Twice.Tables n a b c} {h : Spec.Coeff n} {H Z : Program} {s t : State}
variable {T : ℕ → ℕ} {plan : Schedule} {K : ℕ} {ρ δ : ℝ}
  {μ ν : PMF (Exit (Answer a b c n))} {x y : Exit (Answer a b c n)}

private theorem price_slack {A B n i : ℕ} (lt : B+1 ≤ A) (small : i ≤ B) :
    RectSetup.unitBound n B + i ≤ RectSetup.unitBound n A := by
  have sq : (n+B+3+1)^2 ≤ (n+A+3)^2 := Nat.pow_le_pow_left (by omega) _
  rw [add_sq] at sq
  change 1 + 3*B + (n+B+3)^2 + i ≤ 1 + 3*A + (n+A+3)^2
  simp only [mul_one, one_pow] at sq
  omega

theorem setup_slack {pc : ℕ} (space : Space p n a b c d q) :
    (RectSetup.window p n a b c d).unit (pc+38) * RectSetup.ticks n + c.size ≤
      RectSetup.fee p n a b c d pc := by
  let B := (max (RectSetup.ceiling p n a b c d) (pc+38)).size
  have high : 1 ≤ p.free.size := Nat.size_le_size (show 1 ≤ p.free by
    have := space.high
    omega)
  have spare : B+1 ≤ RectSetup.addrWidth p n a b c d pc := by
    suffices B ≤ p.free.size + n.size + a.size + b.size + c.size + d.size + pc.size + 6 by
      rw [RectSetup.addrWidth_eq]
      exact Nat.succ_le_succ this
    have endSize : (pc+38).size ≤ max pc.size 6 + 1 := WalkFinish.sum_size pc 38
    have pad := WalkFinish.sum_size p.free n
    simp only [B, RectSetup.ceiling, Incumbent.max_size]
    omega
  have small : c.size ≤ B := Nat.size_le_size (by unfold RectSetup.ceiling; omega)
  have le := price_slack (n := n) spare small
  have len : RectSetup.ticks n ≤ 33+6*n := by rw [RectSetup.tick_count]; omega
  have one : 0 < RectSetup.ticks n := by rw [RectSetup.tick_count]; omega
  change RectSetup.unitBound n B * RectSetup.ticks n + c.size ≤ _
  apply le_trans _ (Nat.mul_le_mul le len)
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ one) _

theorem guest_slack (e : RectSetup.Complete H Z T plan K p C D R h s ν)
    (y) (hy : y ∈ ν.support) :
    y.state.time + c.size ≤ s.time + RectSetup.totalTime plan K p n a b c d q
      (rowWidth C R h) (coeffWidth D R h) s.pc Z := by
  obtain ⟨t, μ, setup, part, rfl⟩ := e.traced
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
  have start := setup.physical.span.time
  have space := setup_slack (pc := s.pc) setup.input.space
  have rest := (part.paid x hx).1
  rw [setup.physical.pc] at rest
  simp only [Exit.after, RectSetup.totalTime]
  omega

#print axioms setup_slack
#print axioms guest_slack

end CVPRelease.RectKeep

