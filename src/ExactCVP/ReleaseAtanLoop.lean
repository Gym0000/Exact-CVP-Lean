import ExactCVP.ReleaseSeries
import ExactCVP.Base
import ExactCVP.ReleaseAtanLoopBudget

/-!
# Fixed-text RAM evaluation of `Series.atan` and `Series.piRatio`

* `atan_run` and `piRatio_run` give `Compose.Runs` using prefix field bounds.
  Their `_of_width` versions need only a polynomial width in the inputs.
* `atan_placed` and `piRatio_placed` expose the return state and real charges
  for the same texts in arbitrary caller programs.
* The pass reads 200 and 201 and returns fields in 20 through 24.
  The wrapper reads 202 and returns the unreduced pair in 20 and 21.
  No other entry values are constrained, even in the write sets.
-/

namespace CVPRelease.AtanLoop

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Series

/-- A single return state and instruction count work at every placement
starting at `s.pc`. The write bound holds throughout the run. The `Span`
includes the pure RAM execution, prefix instruction bounds and the clock
bound at the actual instruction count. The last inequality charges the
advertised budget at the caller's price, including jump-target addresses. -/
def PlacedRun (w : Window) (t : Text) (s : State) (ticks : ℕ) (E : Finset ℕ)
    (post : Memory → Prop) : Prop :=
  ∃ (z : State) (n : ℕ), n ≤ ticks ∧ z.pc = s.pc + (lowered t).size ∧
    z.halted = false ∧ post z.mem ∧ SameOutside E s.mem z.mem ∧
    PrefixIn t s.mem n E ∧
    ∀ P, At P s.pc (fragment ctl (lowered t) s.pc) →
      WritePrefix P s n E ∧
      (∀ i ≤ n, ∀ v ∈ (run P i s).support, SameOutside E s.mem v.mem) ∧
      ∀ L, s.pc + (lowered t).size ≤ L →
        Span w L P s z n ∧ z.time ≤ s.time + w.unit L * ticks

variable {w : Window} {s : State}

theorem placed_of_runs {t : Text} {ticks : ℕ} {E : Finset ℕ} {post : Memory → Prop}
    (live : s.halted = false) (h : Runs w t s.mem ticks E post) :
    PlacedRun w t s ticks E post := by
  obtain ⟨m, n, path, bound, out, fr, writes⟩ := h
  obtain ⟨z, hz, pc, running, span⟩ := path s rfl
  refine ⟨z, n, bound, pc, running live, hz.symm ▸ out, hz.symm ▸ fr, writes, ?_⟩
  intro P placed
  have wp := writes P s rfl live placed
  refine ⟨wp, wp.frame, ?_⟩
  intro L limit
  have actual := span P live placed L limit
  exact ⟨actual, actual.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _)⟩

/-- A live caller can place the 24-instruction pass at any program counter. -/
theorem atan_placed {c : ℤ} {k : ℕ} (live : s.halted = false) (room : ctl < w.hi)
    (wide : atanWidth c k ≤ (w.env 0).width)
    (hc : s.mem 200 = c) (hk : s.mem 201 = (k : ℤ)) :
    PlacedRun w atanText s (atanTicks k) passRegs (fun u => FieldsAt u (atan c k)) :=
  placed_of_runs live (atan_run_of_width room wide hc hk)

/-- A live caller can place the 66-instruction wrapper at any program counter. -/
theorem piRatio_placed {j : ℕ} (live : s.halted = false) (room : ctl < w.hi)
    (wide : piWidth j ≤ (w.env 0).width) (input : s.mem 202 = (j : ℤ)) :
    PlacedRun w piText s (piTicks j) piRegs (fun u => PairAt u (piRatio j)) :=
  placed_of_runs live (piRatio_run_of_width room wide input)

end CVPRelease.AtanLoop
