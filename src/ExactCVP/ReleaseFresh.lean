import ExactCVP.ReleaseStep
import ExactCVP.ReleaseAddress
import ExactCVP.ReleaseFreshSpan

/-!
# One-step simulation for random bits and constants

The host executes a complete block of the placed compiler output. For
a random write a single fair coin indexes both the guest transition and
the full host return state, including its outcome-dependent clock.
-/

namespace CVPRelease.Fresh

open LinftySVP.Algorithm CVPRelease.Simulation

variable {H G : Program} {base F : ℕ} {z : Mark} {s : State} {d : ℕ} {v : ℤ}

/-- A random write uses exactly one physical coin. Both outcomes append
the destination, including the outcome that erases the data cell. -/
theorem randBit_step (pl : Guest.Placed H base (Compile.program base G))
    (h : Inv G base F z s) (live : z.guest.halted = false)
    (fetch : G[z.guest.pc]? = some (.randBit d)) :
    Realizes H G base F z s 1 := by
  have block := Compile.here pl fetch
  rw [← h.pc_live live fetch] at block
  obtain ⟨t, host, paths, _⟩ := randBit_exec block h.live h.high h.regs
  refine one_random coin (fun b => writeState z.guest d (bitValue b) 0) t
    (fun _ => z.journal ++ [d]) (coin_run live fetch) host le_rfl ?_
  intro b
  exact write_span h (h.location_next live fetch) (by cases b <;> decide) (paths b)

/-- An arbitrary signed literal is stored and journaled, with all seven
physical padding instructions charged before the next guest boundary. -/
theorem const_step (pl : Guest.Placed H base (Compile.program base G))
    (h : Inv G base F z s) (live : z.guest.halted = false)
    (fetch : G[z.guest.pc]? = some (.const d v)) :
    Realizes H G base F z s 1 := by
  have block := Compile.here pl fetch
  rw [← h.pc_live live fetch] at block
  obtain ⟨t, host, path⟩ := const_exec block h.live h.high h.regs
  have guest : run G 1 z.guest = PMF.pure (writeState z.guest d v (bits v)) := by
    rw [run_one, step_const G z.guest d v live fetch]
    rfl
  exact one_deterministic guest host le_rfl
    (write_span h (h.location_next live fetch) (Nat.le_succ _) path)

end CVPRelease.Fresh
