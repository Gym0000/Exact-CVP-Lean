import ExactCVP.ReleaseSamplingABI
import ExactCVP.ReleaseGaussRAM
import ExactCVP.ReleaseAttemptPlacement

/-!
# One charged shifted scalar rejection attempt

Use `runs_of_width` with the caller's window, or `runs` to select the
quartic width of `width_eq`. The public postcondition is the ABI answer.
`exact_of_width` also supplies the returned parameters, frame and exact
count. The header and the two input words are protected throughout.
The control register 256 is the only destination above 243. It returns
with value one. No initial value of this register is required.

Use `execution` for the actual clock sum and peak at a given placement.
`call_in_run` splits a valid execution at the two ends of the call.
`invalid_fetches` lists every instruction of the invalid path.

Compile Text, Bounds, Prepare, Branch, Call, Runs, Image, Trace, Placement,
then this file and finally Tests.
-/

namespace CVPRelease.Attempt

open LinftySVP.Algorithm hiding h
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open SamplingABI
open ScalarBounds (ratBits)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {W : Window} {m : Memory} {q c : ℚ} {w p i u : ℕ} {s : State}

/-- A fixed register window, with a bound independent of the index and coin. -/
theorem runs (a : Header m q c p) (r : Words m i u) (hq : 0 < q) (hp : 1 ≤ p)
    (hw : ratBits q ≤ w) (hc : ratBits c ≤ w) (hi : i < 2^indexSize q c p) (hu : u < 2^h p) :
    Runs (window (w+p)) text m (ticks p) writes (fun z => Answer z (SamplingABI.test q c p i u)) :=
  runs_of_width (window_room _) (window_width _) a r hq hp hw hc hi hu

theorem exact_run (a : Header m q c p) (r : Words m i u) (hq : 0 < q) (hp : 1 ≤ p)
    (hw : ratBits q ≤ w) (hc : ratBits c ≤ w) (hi : i < 2^indexSize q c p) (hu : u < 2^h p) :
    ExpLoop.Exact (window (w+p)) text m (steps q c p i u) writes (Result m q c p i u) :=
  exact_of_width (window_room _) (window_width _) a r hq hp hw hc hi hu

/-- One witness for every caller containing this fragment at the entry PC,
and for every caller limit covering the return PC. -/
theorem placed_of_width (room : ctl < W.hi) (wide : width (w+p) ≤ (W.env 0).width)
    (live : s.halted = false) (a : Header s.mem q c p) (r : Words s.mem i u) (hq : 0 < q) (hp : 1 ≤ p)
    (hw : ratBits q ≤ w) (hc : ratBits c ≤ w) (hi : i < 2^indexSize q c p) (hu : u < 2^h p) :
    AtanLoop.PlacedRun W text s (ticks p) writes (Result s.mem q c p i u) :=
  AtanLoop.placed_of_runs live (result_of_width room wide a r hq hp hw hc hi hu)

theorem placed (live : s.halted = false)
    (a : Header s.mem q c p) (r : Words s.mem i u) (hq : 0 < q) (hp : 1 ≤ p)
    (hw : ratBits q ≤ w) (hc : ratBits c ≤ w) (hi : i < 2^indexSize q c p) (hu : u < 2^h p) :
    AtanLoop.PlacedRun (window (w+p)) text s (ticks p) writes (Result s.mem q c p i u) :=
  placed_of_width (window_room _) (window_width _) live a r hq hp hw hc hi hu

/-- The library price with address bits A and the polynomial data width.
At a large PC the jump target can contribute more bits than the registers. -/
def unitCost (t A : ℕ) : ℕ := 1 + 3*A + Nat.pow (width t + A + 2 + 1) 2

theorem unitCost_eq (t L : ℕ) :
    (window t).unit L = unitCost t (addressBits (max 258 L)) := rfl

/-- All observations are about the very same execution in P. The data
bound and peak do not grow when the caller moves the code. -/
structure Execution (W : Window) (L : ℕ) (P : Program) (s z : State) (q c : ℚ)
    (w p i u : ℕ) (n : ℕ) : Prop where
  count : n = steps q c p i u
  budget : n ≤ ticks p
  span : Span W L P s z n
  pc : z.pc = s.pc + 135
  live : z.halted = false
  result : Result s.mem q c p i u z.mem
  frame : SameOutside writes s.mem z.mem
  pre : PrefixIn text s.mem n writes
  written : WritePrefix P s n writes
  preserved : ∀ j ≤ n, ∀ v ∈ (run P j s).support,
    SameOutside writes s.mem v.mem ∧ Header v.mem q c p ∧ Words v.mem i u
  data : LinkedBounds.PrefixBounds P s n 258 (width (w+p))
  cost : ∃ states ops, GaussRAM.PriceTrace P s z n states ops ∧
    z.time = s.time + ∑ j ∈ Finset.range n, instructionCost (states j).mem (ops j)
  peak : z.peak ≤ max s.peak (space s.mem + 24*(2*width (w+p)+11))
  time : z.time ≤ s.time + W.unit L * ticks p

variable {P : Program} {L : ℕ}

/-- The protected ranges include 225, the two words and every caller
address at or above 244 except the branch control cell. -/
theorem Execution.protected_at {z : State} {n : ℕ}
    (e : Execution W L P s z q c w p i u n)
    {j : ℕ} (hj : j ≤ n) {v : State} (hv : v ∈ (run P j s).support) (a : ℕ)
    (ha : (204 ≤ a ∧ a < 210) ∨ (213 ≤ a ∧ a < 242) ∨ (244 ≤ a ∧ a ≠ 256)) :
    v.mem a = s.mem a :=
  protected_cells (e.preserved j hj v hv).1 a ha

/-- Real step, write, space and price guarantees at an arbitrary placement. -/
theorem execution_of_width (room : ctl < W.hi) (wide : width (w+p) ≤ (W.env 0).width)
    (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered text) s.pc))
    (limit : s.pc+135 ≤ L) (a : Header s.mem q c p) (r : Words s.mem i u) (hq : 0 < q) (hp : 1 ≤ p)
    (hw : ratBits q ≤ w) (hc : ratBits c ≤ w) (hi : i < 2^indexSize q c p) (hu : u < 2^h p) :
    ∃ z, Execution W L P s z q c w p i u (steps q c p i u) := by
  obtain ⟨m, path, out, frame, pre⟩ := exact_of_width room wide a r hq hp hw hc hi hu
  obtain ⟨z, mem, pc, running, actual⟩ := path s rfl
  have span := actual P live code L (by rw [text_size]; exact limit)
  have wr := pre P s rfl live code
  have data := direct_prefix live code a r hq hp hw hc hi hu
  obtain ⟨states, ops, trace⟩ := data.trace span.run
  have bound := steps_le q c hp i u
  refine ⟨z, rfl, bound, span, pc, running live, mem.symm ▸ out, mem.symm ▸ frame,
    pre, wr, ?_, data.bounds, ⟨states, ops, trace, trace.time⟩, peak_bound trace data wr,
    span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _)⟩
  intro j hj v hv
  have fr := wr.frame j hj v hv
  exact ⟨fr, header_frame a fr, words_frame r fr⟩

/-- The canonical window needs only the placed image and a live entry. -/
theorem execution (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered text) s.pc))
    (a : Header s.mem q c p) (r : Words s.mem i u) (hq : 0 < q) (hp : 1 ≤ p)
    (hw : ratBits q ≤ w) (hc : ratBits c ≤ w) (hi : i < 2^indexSize q c p) (hu : u < 2^h p) :
    ∃ z, Execution (window (w+p)) (s.pc+135) P s z q c w p i u (steps q c p i u) :=
  execution_of_width (window_room _) (window_width _) live code le_rfl a r hq hp hw hc hi hu

end CVPRelease.Attempt
