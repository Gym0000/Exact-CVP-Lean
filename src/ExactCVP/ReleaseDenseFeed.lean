import ExactCVP.ReleaseGroupEngine
import ExactCVP.ReleaseOrientProgram
import ExactCVP.ReleaseScoreRAM
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseDenseFeedStores
import ExactCVP.ReleaseDenseFeedBoundary

/-!
# Feeding dense coefficient lists to the two physical group entries

* `Input` takes the strict product test, the old layout and arrays, the
  original words in 120–131 and 212, and the clean suffix at F.
  `Input.of_words` accepts flattened signed tables. Bases can coincide.
* `forwardText` and `reverseText` are fixed 66-instruction setups.
  `forward` and `reverse` include the relocated GroupEntry. Each takes
  the failure destination and its own base PC. Acceptance falls through
  at base + 872. The caller owns the original register snapshot.
* `setup_runs`, `SetupRun.contract`, and `SetupRun.store` give the library
  certificate, exact machine clock and every physical clear. Both orders
  preserve 190 and copy the true target pointer to 182. The zero row is
  [F,F+m), and the draw starts at F+m.
* `contract` and `execute` run through the real entry. `Call.draw` locates
  the random fetches. `Call.realize` gives a physical exit for each draw.
  `Arrived.accepted` and `Arrived.rejected` recover the two continuations.
* `both` gives the two independent tape and sample laws. `replay_both`
  interprets these exits in the original search. `engine` and
  `paired_engine` additionally use the downstream group contracts.
* `setupPrice` is quadratic in input bit lengths. `price_bound` charges
  through GroupEntry using the same polynomial for both orders. The
  multiplier is the quota plus both list lengths plus one.
-/

namespace CVPRelease.DenseFeed
open LinftySVP.Algorithm (Memory State Program run)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Layered.Main (Text)
open RSA.RAM.Lib (WordsAt zm PrefixIn)
open RSA.RAM.Lib.Compose (Runs)
open CVP.Parameters (hot)
open FlagImage (Stage)
open Truncate (pairLaw)

def forwardText : Text := setup .forward
def reverseText : Text := setup .reverse
def forward : ℕ → ℕ → Program := program .forward
def reverse : ℕ → ℕ → Program := program .reverse

variable {m n p q : ℕ} {d : Source m n} {o : Side} {u : Memory}
    {P J Z : Program} {s y : State} {T : ℕ → ℕ} {b c : GroupEngine.Budget}

theorem orientations (d : Source m n) :
    d.gate .forward =
      ⟨d.c, Twice.prepare d.B d.t d.t 0, d.xs, d.ys, ActualTags.bitLift d.w,
        d.matrix, d.target, d.F, d.X, d.Y, d.shift, d.F+m⟩ ∧
    d.gate .reverse =
      ⟨d.c, Twice.prepare d.B d.t 0 d.t, d.ys, d.xs, ActualTags.bitLift d.w,
        d.matrix, d.F, d.target, d.Y, d.X, d.shift, d.F+m⟩ :=
  ⟨rfl, rfl⟩

/-- Five untagged arrays in their original order and at their original bases. -/
structure Original (d : Source m n) (u : Memory) : Prop where
  xs : WordsAt u d.X (d.xs.flatMap List.ofFn)
  ys : WordsAt u d.Y (d.ys.flatMap List.ofFn)
  shift : WordsAt u d.shift (List.ofFn (ActualTags.bitLift d.w))
  matrix : WordsAt u d.matrix (zm (Matrix.of (ScoreRAM.clearedX d.B d.t)))
  target : WordsAt u d.target (List.ofFn (ScoreRAM.clearedV d.B d.t))

theorem original_iff : Original d u ↔ Arrays d u := by
  constructor
  · intro a
    exact ⟨ParityRows.raw_iff.mpr a.xs, ParityRows.raw_iff.mpr a.ys,
      Edge.rowAt_iff_words.mpr a.shift, Edge.tableAt_iff_words.mpr a.matrix,
      Edge.rowAt_iff_words.mpr a.target⟩
  · intro a
    exact ⟨ParityRows.raw_iff.mp a.xs, ParityRows.raw_iff.mp a.ys,
      Edge.rowAt_iff_words.mp a.shift, Edge.tableAt_iff_words.mp a.matrix,
      Edge.rowAt_iff_words.mp a.target⟩

theorem Input.of_words (large : 2 ^ n < d.xs.length * d.ys.length * 2 ^ hot d.c n)
    (layout : Layout d) (arrays : Original d u) (words : Words d u)
    (fresh : Guest.Clean d.F u) : Input d u :=
  ⟨large, layout, original_iff.mp arrays, words, fresh⟩

/-- A single caller certificate for the deterministic prefix and the
variable-duration stage. The memory and time at the deterministic cut
are witnessed by the same run that enters the placed group program. -/
theorem contract (h : Input d s.mem) (live : s.halted = false)
    (site : Guest.Placed P s.pc (program o p s.pc)) :
    ∃ t μ, Call d o P s p t μ ∧
      Runs (ScheduleRAM.window d.width) (setup o) s.mem 66 (writes o)
        (fun v => v = t.mem ∧ Ready d o s.mem v ∧ SameOutside (writes o) s.mem v) ∧
      PrefixIn (setup o) s.mem 66 (writes o) ∧
      run P 66 s = PMF.pure t ∧ t.pc = s.pc+66 ∧ t.halted = false ∧
      t.time = s.time + Clear.blockCharge (ops o) s.mem ∧ t.time ≤ s.time + setupPrice d ∧
      GroupGate.Input (d.gate o) t.mem ∧ Guest.Clean (d.F+m) t.mem ∧
      t.mem 182 = (d.target : ℤ) ∧ t.mem 190 = s.mem 190 ∧ Cleared t.mem ∧
      μ.map (observe d o) = Truncate.uniform (d.gate o).Draw ∧
      ∀ x ∈ μ.support,
        Arrived d o P s t p x.value x.state ∧
        x.state ∈ (run P x.ticks s).support ∧
        x.ticks ≤ price d P.length p ∧ x.state.time ≤ s.time + price d P.length p ∧
        SameOutside (footprint (d.gate o) x.value) s.mem x.state.mem ∧
        x.state.mem 190 = s.mem 190 ∧ Cleared x.state.mem ∧
        Original d x.state.mem ∧
        Edge.RowAt x.state.mem (x.state.mem 182).toNat (ScoreRAM.clearedV d.B d.t) ∧
        Guest.Clean (x.state.mem 173).toNat x.state.mem := by
  obtain ⟨t, μ, call⟩ := execute h live site
  obtain ⟨lib, pre, path, pc, on, clock, paid, _⟩ := call.setup.contract
  have out := call.setup.ready
  refine ⟨t, μ, call, lib, pre, path, pc, on, clock, paid, out.input, out.fresh,
    out.target, out.anchor, out.cleared, call.uniform, ?_⟩
  intro x hx
  obtain ⟨a, time⟩ := call.stage.post x hx
  exact ⟨a, call.stage.segment.physical x hx, call.stage.segment.bounded x hx, time,
    a.frame call.setup, a.anchor, a.cleared, original_iff.mpr a.arrays, a.trueTarget,
    by rw [a.free, Int.toNat_natCast]; exact a.clean⟩

/-- If the two local traversal contracts are supplied, reading the
independently placed results and applying the specified comparison gives
the original dense law. The two starting states each supply their own
original words. This theorem performs no stack save or restore. -/
theorem paired_engine (x : Input d s.mem) (y₀ : Input d y.mem)
    (liveX : s.halted = false) (liveY : y.halted = false)
    (left : Guest.Placed P s.pc (forward p s.pc))
    (right : Guest.Placed J y.pc (reverse q y.pc))
    (roomX : GroupAbort.stop (d.gate .forward) ≤ d.F+m+b.growth)
    (roomY : GroupAbort.stop (d.gate .reverse) ≤ d.F+m+c.growth)
    (taskX : Needed d .forward P Z T s p b) (taskY : Needed d .reverse J Z T y q c) :
    ∃ t z μ ν, SetupRun d .forward P s t ∧ SetupRun d .reverse J y z ∧
      Stage P s (price d P.length p + GroupEngine.reserve (d.gate .forward) b)
        (law d .forward Z T) (Finished d .forward s t p b) μ ∧
      Stage J y (price d J.length q + GroupEngine.reserve (d.gate .reverse) c)
        (law d .reverse Z T) (Finished d .reverse y z q c) ν ∧
      (pairLaw μ ν).map (fun e => Orient.combine d.B d.t
        (GroupEngine.read n e.1.state.mem) (GroupEngine.read n e.2.state.mem)) =
        Orient.law d.c d.B d.t d.w d.xs d.ys Z T := by
  obtain ⟨t, μ, fx, sx, readX⟩ := engine x liveX left roomX taskX
  obtain ⟨z, ν, fy, sy, readY⟩ := engine y₀ liveY right roomY taskY
  refine ⟨t, z, μ, ν, fx, fy, sx, sy, ?_⟩
  have eq := orient x.dense Z T
  rw [← readX, ← readY, ← map_pair, PMF.map_comp] at eq
  exact eq

#print axioms Source.gate
#print axioms setup
#print axioms image
#print axioms jointText
#print axioms program
#print axioms forwardText
#print axioms reverseText
#print axioms forward
#print axioms reverse
#print axioms orientations
#print axioms Source.placement
#print axioms Source.lengths
#print axioms Input.of_words
#print axioms approved
#print axioms fixed
#print axioms length
#print axioms clean
#print axioms zero_suffix
#print axioms anchor_safe
#print axioms high_safe
#print axioms setup_runs
#print axioms SetupRun.contract
#print axioms SetupRun.store
#print axioms prefixIn
#print axioms common_frame
#print axioms price_bound
#print axioms execute
#print axioms Arrived.accepted
#print axioms Arrived.rejected
#print axioms Arrived.trueTarget
#print axioms Arrived.frame
#print axioms contract
#print axioms Call.draw
#print axioms Call.uniform
#print axioms Call.fair
#print axioms Call.realize
#print axioms both
#print axioms replay_both
#print axioms engine
#print axioms paired_engine
#print axioms Test.split_edge
#print axioms Test.dirty
#print axioms Test.signed_return
#print axioms Test.equality
#print axioms Test.over_by_one
#print axioms Test.reverse_overflow
end CVPRelease.DenseFeed
