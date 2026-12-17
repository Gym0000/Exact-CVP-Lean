import ExactCVP.ReleaseRoll
import ExactCVP.ReleaseAttempt
import ExactCVP.ReleaseSetup
import ExactCVP.ReleaseScalarLoopPlaced
import ExactCVP.ReleaseScalarLoopBoundary
import ExactCVP.ReleaseScalarLoopWriter

/-!
# One whole shifted Gaussian scalar on the resident tag tape

* `release` gives the direct scalar equality in the library judgment.
  `runs_of_width` exposes the full return interface, and `runs` supplies
  a window ending exactly at the end of the tape.
* `certificate` includes the actual setup count and the sum of all
  executed round lengths. `placed` and `execution_of_width` expose the
  charged return state, including price trace and peak space.
* `Result.success` and `Result.exhausted` specify registers 242 and 244,
  the physical attempt count in 246 and the cursor in 225. The counter
  in 235 is the original cap. The guard in 245 is zero on either exit.
* `run_then` links a certified consumer. `Execution.continue_run` applies
  to arbitrary remaining fuel in the caller, including randomized code.
* `after_writer` handles a preceding fair-tape writer in that same program.
  `return_law` gives the unconditional law and Gaussian TV bound at return.

There is no randomness or allocation in this fragment. The input tape
may have any contents, and the entire unused suffix remains tagged.
-/

namespace CVPRelease.ScalarLoop

open LinftySVP.Algorithm hiding h
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open SamplingABI
open ScalarBounds (ratBits attempts)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {W : Window} {m : Memory} {q c : ℚ} {w p src : ℕ}
  {x : Scalar.Tape (tapeSize q c p)}

/-- End-to-end equality for the fixed 272-instruction fragment. -/
theorem release (hq : 0 < q) (hp : 1 ≤ p) (hw : ratBits q ≤ w) (hc : ratBits c ≤ w)
    (input : Input m q c p) (base : m 225 = (src : ℤ)) (high : 257 < src)
    (tags : Pilot.B.Tagged m src (List.ofFn x))
    (room : src + tapeSize q c p ≤ W.hi) (wide : width (w+p) ≤ W.width) :
    Runs W text m (ticks q c w p) writes (fun u =>
      u 244 = IntegerSampler.program q c (1 / 2 ^ p) (Scalar.reindex (tape_eq hq c p) x) ∧
      Result hq src x u ∧ bits (u 244) ≤ w+p+5) :=
  (runs_of_width hq hp hw hc input base high tags room wide).result fun _ _ r =>
    ⟨r.scalar, r, r.scalar_bits hp hw hc⟩

/-- With intrinsic widths there is no user-supplied size parameter. -/
theorem intrinsic_run (hq : 0 < q) (hp : 1 ≤ p)
    (input : Input m q c p) (base : m 225 = (src : ℤ)) (high : 257 < src)
    (tags : Pilot.B.Tagged m src (List.ofFn x)) :
    Runs (window src (tapeSize q c p) (ScalarBounds.inputBits q c+p) high) text m
      (polynomial (ScalarBounds.inputBits q c) p) writes (Result hq src x) :=
  (runs hq hp (le_max_left _ _) (le_max_right _ _) input base high tags).mono
    (Finset.Subset.refl _) (ticks_le c hq (le_max_left _ _) hp) (fun _ _ r => r)

/-- Compose with a real consumer using the untouched caller frame and
the returned registers. The budget and write set cover both fragments. -/
theorem run_then {next : Text} {k : ℕ} {E : Finset ℕ} {post : Memory → Prop}
    (b : Bounds W q c w p src) (input : Input m q c p)
    (base : m 225 = (src : ℤ)) (tags : Pilot.B.Tagged m src (List.ofFn x))
    (cont : ∀ u, SameOutside writes m u → Result b.positive src x u → Runs W next u k E post) :
    Runs W (.seq text next) m (ticks q c w p + k) (writes ∪ E) post :=
  (runs_of_bounds b input base tags).seq cont

/-- A live return in an arbitrary caller, with all prefix guarantees
and restart at the precise fuel breakpoint. -/
theorem placed_run {P : Program} {s : State}
    (b : Bounds W q c w p src) (input : Input s.mem q c p)
    (base : s.mem 225 = (src : ℤ)) (tags : Pilot.B.Tagged s.mem src (List.ofFn x))
    (live : s.halted = false) (code : At P s.pc (fragment ctl (lowered text) s.pc)) :
    ∃ n z, n ≤ polynomial w p ∧ run P n s = PMF.pure z ∧ z.pc = s.pc + 272 ∧
      z.halted = false ∧ Result b.positive src x z.mem ∧
      PrefixIn text s.mem n writes ∧ WritePrefix P s n writes ∧ SameOutside writes s.mem z.mem ∧
      (∀ j ≤ n, ∀ v ∈ (run P j s).support, SameOutside writes s.mem v.mem ∧
        Input v.mem q c p ∧ Pilot.B.Tagged v.mem src (List.ofFn x)) ∧
      LinkedBounds.PrefixBounds P s n W.hi (W.env 272).width ∧
      z.time ≤ s.time + charge W P.length w p ∧
      ∀ extra, run P (n+extra) s = run P extra z := by
  obtain ⟨z, n, place⟩ := placed b input base tags live
  have e := place P code P.length (placement_limit code)
  refine ⟨n, z, e.account.poly, e.span.run, e.pc, e.live, e.result, e.pre, e.stores, e.frame,
    ?_, e.data.bounds, e.time, e.continue_run⟩
  intro j hj v hv
  obtain ⟨fr, keep, data, _⟩ := e.preserved b.high hj hv
  exact ⟨fr, keep, data⟩

end CVPRelease.ScalarLoop
