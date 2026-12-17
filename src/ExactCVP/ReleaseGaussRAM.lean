import ExactCVP.ReleaseSeriesCoin
import ExactCVP.ReleaseExpLoop
import ExactCVP.ReleaseAtanLoop
import ExactCVP.ReleaseGaussRAMCost

/-!
# A fixed RAM program for the exact finite dyadic exponential coin

* `text` takes the nonnegative precision and numerator and the positive
  denominator in 210, 211, 212. It returns the integer coin in 20.
* `runs` chooses the common window and `runs_of_width` accepts a larger
  caller window. `runs_signed` takes all inputs directly from memory.
* `exact_run` identifies the number of instructions on both paths.
  `placed` allows any live placement. `execution` gives the return,
  prefix bounds, peak and actual sum of instruction charges.
* `cutoff_exact` has the smaller frame and exact length for the zero branch.
  `below_runs` exposes the returned parameters and fields of the active path.

Compile the files with suffixes Text, Bounds, Double, Blocks, Runs, Count,
Exact, Trace and Cost in that order, followed by this file and the Tests file.
-/

namespace CVPRelease.GaussRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Series
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {m : Memory} {h w : ℕ} {x y : ℤ} {P : Program} {s : State}

/-- Full numerical contract with only the three input words and their
external bounds. Arbitrary initial contents are allowed in the write set. -/
theorem runs (a : Inputs m h x y) (hx : 0 ≤ x) (hy : 0 < y)
    (bx : bits x ≤ w) (by' : bits y ≤ w) :
    Runs (window (w+h)) text m (ticks h) writes (Result h x y) :=
  runs_of_width (window_room _) (window_width _) a hx hy bx by'

/-- Six steps on the cutoff path and exactly `201*h+526` otherwise. -/
theorem exact_run (a : Inputs m h x y) (hx : 0 ≤ x) (hy : 0 < y)
    (bx : bits x ≤ w) (by' : bits y ≤ w) :
    ExpLoop.Exact (window (w+h)) text m (steps h x y) writes (Result h x y) :=
  exact_of_width (window_room _) (window_width _) a hx hy bx by'

/-- A minimal postcondition for composition with later code. -/
theorem coin_runs (a : Inputs m h x y) (hx : 0 ≤ x) (hy : 0 < y)
    (bx : bits x ≤ w) (by' : bits y ≤ w) :
    Runs (window (w+h)) text m (201*h + 526) writes
      (fun n => n 20 = (Series.coin h x y : ℤ)) :=
  (runs a hx hy bx by').result (fun _ _ out => out.answer)

/-- Signed-register version. The original precision is read as a natural
only after proving that its signed representation is nonnegative. -/
theorem runs_signed (hh : 0 ≤ m 210) (hx : 0 ≤ m 211) (hy : 0 < m 212)
    (bx : bits (m 211) ≤ w) (by' : bits (m 212) ≤ w) :
    Runs (window (w+(m 210).toNat)) text m (ticks (m 210).toNat) writes
      (Result (m 210).toNat (m 211) (m 212)) :=
  runs ⟨(Int.toNat_of_nonneg hh).symm, rfl, rfl⟩ hx hy bx by'

/-- A common witness for all caller programs containing the fragment at
the entry PC and all limits that cover the return address. -/
theorem placed (live : s.halted = false) (a : Inputs s.mem h x y)
    (hx : 0 ≤ x) (hy : 0 < y) (bx : bits x ≤ w) (by' : bits y ≤ w) :
    AtanLoop.PlacedRun (window (w+h)) text s (ticks h) writes (Result h x y) :=
  AtanLoop.placed_of_runs live (runs a hx hy bx by')

/-- The library's logarithmic unit cost at address width `A`.
This includes the quadratic price of multiplication and division. -/
def unitCost (t A : ℕ) : ℕ := 1 + 3*A + Nat.pow (width t + A + 2 + 1) 2

theorem unitCost_eq (t L : ℕ) :
    (window t).unit L = unitCost t (addressBits (max 258 L)) := rfl

/-- Actual return at an arbitrary PC. The functional answer, instruction
bounds, prefix frame and clock inequalities all use the same step count.
The caller need only supply the placed image and a live entry. -/
theorem execution (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered text) s.pc))
    (a : Inputs s.mem h x y) (hx : 0 ≤ x) (hy : 0 < y)
    (bx : bits x ≤ w) (by' : bits y ≤ w) :
    ∃ (z : State) (n : ℕ), n = steps h x y ∧ n ≤ 201*h + 526 ∧
      run P n s = PMF.pure z ∧ z.pc = s.pc + 111 ∧ z.halted = false ∧
      Result h x y z.mem ∧ SameOutside writes s.mem z.mem ∧
      PrefixIn text s.mem n writes ∧ WritePrefix P s n writes ∧
      (∀ i ≤ n, ∀ v ∈ (run P i s).support,
        SameOutside writes s.mem v.mem ∧ Inputs v.mem h x y) ∧
      LinkedBounds.PrefixBounds P s n 258 (width (w+h)) ∧
      (∃ q op, PriceTrace P s z n q op ∧
        z.time = s.time + ∑ j ∈ Finset.range n, instructionCost (q j).mem (op j)) ∧
      z.peak ≤ max s.peak (space s.mem + 19*(2*width (w+h)+11)) ∧
      z.time ≤ s.time + unitCost (w+h) (addressBits (max 258 (s.pc+111))) * n ∧
      z.time ≤ s.time + unitCost (w+h) (addressBits (max 258 (s.pc+111))) * (201*h + 526) := by
  obtain ⟨u, path, out, frame, pre⟩ := exact_run a hx hy bx by'
  obtain ⟨z, mem, pc, running, actual⟩ := path s rfl
  have span := actual P live code (s.pc+111) (by rw [text_size])
  have written := pre P s rfl live code
  have data := direct_prefix live code a hx hy bx by'
  obtain ⟨q, op, trace⟩ := data.trace span.run
  have count := steps_le h x y
  have budget := span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ count) _)
  refine ⟨z, steps h x y, rfl, count, span.run, pc, running live, mem.symm ▸ out,
    mem.symm ▸ frame, pre, written, ?_, data.bounds, ⟨q, op, trace, trace.time⟩,
    trace.peak data written, span.time, budget⟩
  intro i hi v hv
  have fr := written.frame i hi v hv
  exact ⟨fr, a.frame fr⟩

end CVPRelease.GaussRAM
