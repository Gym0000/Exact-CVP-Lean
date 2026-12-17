import ExactCVP.ReleaseSeries
import ExactCVP.Base
import ExactCVP.ReleaseExpLoopTrace

/-!
# Fixed exponential sum and rounded reciprocal

For a caller-supplied window use `sum_runs` and `runs`. The variants below
choose a window with no heap and use only input and field widths.
For exact counts use `sum_exact` and `exact_run`. The theorem `placed` exposes
both returning intervals in arbitrary caller text and the division charge.
The theorem `execution` gives the exact total charge, a uniform price bound,
and the peak including pre-existing memory.

Build the files with suffixes Text, Bounds, Blocks, Runs, Placement,
Cost, Space and Trace in that order, then this file and the Tests file.
-/

namespace CVPRelease.ExpLoop

open LinftySVP.Algorithm LinftySVP.Layered.Main
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Series

/-- No indirect cells are allocated. Address 257 is left untouched. -/
def window (d : ℕ) : Window := ⟨258, 258, d, by decide⟩

theorem window_room (d : ℕ) : 256 < (window d).hi := by change 256 < 258; decide

theorem window_width (d : ℕ) : d ≤ ((window d).env 0).width := by
  simp [window, Window.env]
  omega

variable {m : Memory} {u v : ℤ} {k h w b : ℕ}

/-- All four physical outputs of the unreduced recurrence. -/
theorem partialSum_runs (x : Inputs m u v k h) (hu : 0 ≤ u) (hv : 0 < v)
    (size : InputBits w u v k h) (bound : SeriesBound b u v k) :
    Runs (window (max w b)) sumText m (10*k + 9) sumWrites
      (fun n => Fields n (partialSum u v k)) :=
  (sum_runs (window_room (max w b)) (window_width _)
    x hu hv size bound).result (fun _ _ s => s.fields)

/-- Integer output in cell 20, with no hypothesis about initial scratch. -/
theorem rounded_runs (x : Inputs m u v k h) (hu : 0 ≤ u) (hv : 0 < v)
    (size : InputBits w u v k h) (bound : SeriesBound b u v k) :
    Runs (window (w+b+1)) text m (10*k + 13) writes
      (fun n => n 20 = (Series.round h (partialSum u v k) : ℤ)) :=
  (runs (window_room (w+b+1)) (window_width _)
    x hu hv size bound).result (fun _ _ s => s.answer)

open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

/-- Concrete resource and output contract at any live entry in a caller's
program. The caller pays its own address width and keeps all initial space
in the bound. The countdown uses no memory indexed by k. -/
theorem execution {P : Program} {s : State} {L : ℕ}
    (x : Inputs s.mem u v k h) (hu : 0 ≤ u) (hv : 0 < v)
    (size : InputBits w u v k h) (bound : SeriesBound b u v k)
    (live : s.halted = false) (code : At P s.pc (fragment ctl (lowered text) s.pc))
    (limit : s.pc + 22 ≤ L) :
    ∃ z : State, run P (10*k+13) s = PMF.pure z ∧
      z.pc = s.pc + 22 ∧ z.halted = false ∧
      z.mem 20 = (Series.round h (partialSum u v k) : ℤ) ∧
      Fields z.mem (partialSum u v k) ∧
      SameOutside writes s.mem z.mem ∧ WritePrefix P s (10*k+13) writes ∧
      LinkedBounds.PrefixBounds P s (10*k+13) 258 ((window (w+b+1)).env L).width ∧
      z.time = s.time + totalCharge s.pc u v k h ∧
      z.time ≤ s.time + (window (w+b+1)).unit L * (10*k+13) ∧
      z.peak ≤ max s.peak (space s.mem + 8*(w+b+11)) := by
  obtain ⟨z, ret, peak, cost⟩ := placed_space (window_room (w+b+1)) (window_width _)
    x hu hv size bound live code limit
  exact ⟨z, ret.span.run, ret.pc, ret.live, ret.value.answer, ret.value.fields,
    ret.frame, ret.written, ret.span.prefix, cost, ret.time, peak⟩

end CVPRelease.ExpLoop
