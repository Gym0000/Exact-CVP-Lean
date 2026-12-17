import ExactCVP.ReleaseActualTags
import ExactCVP.ReleaseTapeRAM
import ExactCVP.ReleaseOutStream
import RSA.RAM.Lib.Scalar.Normalize
import ExactCVP.ReleaseWarmTargetsExample

/-!
# Physical warm targets from the original basis and a tagged tape

The deterministic entry is `targets` (111 instructions). The caller puts
the tape base and n in 200–201, B and t cursors in 202–203, result cursors
in 204–205, and m in 207. The tape has one tag (false = 1, true = 2) per
column. Each rational occupies a signed numerator and positive denominator.
The matrix is row-major. Neither array has padding or a header.

* `single_row` consumes an arbitrary row. `row_runs` identifies the stored
  pairs with both entries of `ActualTags.queries` at an original row index.
* `targets_runs` works in any sufficiently wide window. `warm_targets`
  accepts flat integer fields and gives a common return memory and duration
  at every placement, with the explicit window width `(n+1)*(b+2)+1`.
* `packed_runs` places the five arrays consecutively and derives a field
  bound from the public encoding. It needs no size table in memory.
* `time_eq` and `tempBits_eq` give explicit polynomials for log-cost time
  and every physical write. `Placed.prefix_safe` includes both endpoints.
* `sampled` (126 instructions) prefixes the actual fair-bit sampler.
  `full_tape_targets` gives per-tape exits and `sampled_law` reads back the
  distribution of both raw result arrays at those exits.

Only the pointer bank entries listed in `Regs` and the source cells have
initial-value requirements. Array bounds and separation are in `Layout`.
No rank, nonempty dimension, or sign hypothesis is used.
-/

namespace CVPRelease.WarmTargets

open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Algorithm.LinkedBounds
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Algorithm renaming Program → Host, State → Cpu, run → executeFor,
  addressBits → addrBits, Memory → Mem, bits → wordBits
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec ActualTags

variable {W : Window} {s : Mem} {P : Host} {x : Cpu} {m n b : ℕ} {d : Bases}
  {B : Basis m n} {t : Fin m → ℚ} {w : Fin n → Bool}

/-- The library run, exact word arrays, prefix frame, and all placements
share one witness of the row loop. The width b is only an analysis parameter. -/
theorem warm_targets (place : Layout W d m n) (fields : Widths b B t)
    (regs : Regs s d n m) (mat : WordsAt s d.matrix (qm B))
    (tgt : WordsAt s d.target (fractions (List.ofFn t))) (tape : TapeRAM.Resident s d.tape w) :
    Runs (window W.hi n b) targets s (ticks m n b) (writes d.left d.right m) (fun u =>
      Result d b B t w u ∧
      WordsAt u d.left (fractions (List.ofFn (queries B t w).1)) ∧
      WordsAt u d.right (fractions (List.ofFn (queries B t w).2)) ∧
      ∃ j, j ≤ ticks m n b ∧ PrefixIn targets s j (writes d.left d.right m) ∧
        ∀ (H : Host) (a : Cpu), a.mem = s → a.halted = false → At H a.pc (code a.pc) →
          ∃ z, z.mem = u ∧ Placed W.hi b d B t w H a z j ∧
            WriteWidths H a j (tempBits n b (addrBits (max W.hi H.length))) ∧
            TapeRAM.PrefixSafe H a j (time m n b (addrBits (max W.hi H.length)))
              (writes d.left d.right m)) := by
  have src : Inputs s d B t w := ⟨(qm_iff ..).mp mat, (array_words ..).mpr tgt, tape⟩
  obtain ⟨u, j, path, bound, out, sizes⟩ := targets_trace place fields regs src
  refine ⟨u, j, path.steps, bound, ⟨out, (array_words ..).mp out.left,
    (array_words ..).mp out.right, j, bound, path.writes, ?_⟩, path.frame, path.writes⟩
  intro H a ha live here
  obtain ⟨z, mem, pc, running, span⟩ := path.steps a ha
  have ret : Placed W.hi b d B t w H a z j := by
    refine ⟨bound, pc, running live, ?_, ?_, path.writes H a ha live here,
      span H live here H.length (Pilot.B.drawPlacement_end here (by decide))⟩
    · rw [mem]
      exact out
    · rw [ha, mem]
      exact path.frame
  exact ⟨z, mem, ret, sizes H a ha live here, ret.prefix_safe⟩

/-- Read the two physical fields at each index without decoding, reordering,
or identifying equal rows. This is an observation of a return state. -/
def readPairs (s : Mem) (p m : ℕ) : Fin m → ℤ × ℤ :=
  fun i => (s (p+2*i.val), s (p+2*i.val+1))

def pairs (a : Fin m → ℚ) : Fin m → ℤ × ℤ := fun i => ((a i).num, ((a i).den : ℤ))

theorem readPairs_eq {p : ℕ} {a : Fin m → ℚ} (h : ArrayAt s p a) :
    readPairs s p m = pairs a :=
  funext fun i => Prod.ext (h i).num (h i).den

/-- Joint pushforward law at the actual, possibly different, return ticks.
The observation uses only memory words. The mathematical label on the
exit is retained separately for composition by `Flow.Segment.resume`. -/
theorem sampled_law (place : Layout W d m n) (apart : TapeApart d m n)
    (fields : Widths b B t) (regs : Regs x.mem d n m)
    (mat : WordsAt x.mem d.matrix (qm B))
    (tgt : WordsAt x.mem d.target (fractions (List.ofFn t)))
    (live : x.halted = false) (here : At P x.pc (TapeRAM.image sampled x.pc)) :
    ∃ μ : PMF (Flow.Exit (Fin n → Bool)),
      Flow.Segment P x (TapeRAM.tapeTicks n + ticks m n b) μ ∧
      μ.map (fun e => (readPairs e.state.mem d.left m, readPairs e.state.mem d.right m)) =
        (Draw.fairBits n).map (fun v => (pairs (queries B t v).1, pairs (queries B t v).2)) ∧
      ∀ e ∈ μ.support, Result d b B t e.value e.state.mem ∧ e.state.pc = x.pc + 126 ∧
        e.state.halted = false ∧ SameOutside (sampledWrites d m n) x.mem e.state.mem ∧
        e.state.time ≤ x.time + sampledTime d m n b W.hi P.length ∧
        e.state.peak ≤ TapeRAM.baseline x + 2 * sampledTime d m n b W.hi P.length := by
  obtain ⟨z, j, seg, _, path⟩ := full_tape_targets place apart fields regs
    ((qm_iff ..).mp mat) ((array_words ..).mpr tgt) live here
  refine ⟨_, seg, ?_, ?_⟩
  · rw [PMF.map_comp]
    apply congrArg (PMF.map · (Draw.fairBits n))
    funext v
    have res := (path v).1.result
    exact Prod.ext (readPairs_eq res.left) (readPairs_eq res.right)
  · intro e he
    obtain ⟨v, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp he
    obtain ⟨run, _, pc, _, fr, clock, peak⟩ := path v
    exact ⟨run.result, pc, run.live, fr, clock, peak⟩

#print axioms row
#print axioms targets
#print axioms code
#print axioms sampled
#print axioms targets_coinFree
#print axioms row_size
#print axioms targets_size
#print axioms code_length
#print axioms sampled_size
#print axioms width_eq
#print axioms time_eq
#print axioms tempBits_eq
#print axioms single_row
#print axioms row_runs
#print axioms targets_runs
#print axioms targets_trace
#print axioms targets_sized
#print axioms Placed.operands
#print axioms Placed.prefix_safe
#print axioms Placed.resume
#print axioms warm_targets
#print axioms packed_runs
#print axioms full_tape_targets
#print axioms sampled_law
#print axioms no_rows
#print axioms no_columns
#print axioms example_placed
#print axioms example_execution

end CVPRelease.WarmTargets
