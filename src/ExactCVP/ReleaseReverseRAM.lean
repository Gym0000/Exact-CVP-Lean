import ExactCVP.ReleaseCenterRAM
import ExactCVP.ReleaseIntegerReverse
import ExactCVP.ReleaseSeriesRows
import ExactCVP.ReleaseReverseRAMMixed
import ExactCVP.ReleaseReverseRAMSeries
import ExactCVP.ReleaseReverseRAMPrices

/-!
# The resident reverse-coordinate loop

`text` is a fixed 383-instruction RAM fragment. Registers 248 through 255
hold n, rows, vec, k, qs, src, the reservation per chunk, and p. The
first pass zeros the writable prefix. The second visits rows from k−1
down to 0, loading the width and resetting the cursor to that index's
reserved chunk before each combined center and scalar call.

* `release` uses the mathematical fields and physical words directly.
  `input_iff` gives an alternative with one flat array for each table.
* `prepare_ready`, `one_step` and `runs` expose the invariant, one
  iteration and the full run for any enclosing data window.
* `placed_release` gives the actual ordered call intervals, instruction
  charge, word and sparse space bounds, and continuation. `placed` fixes
  the return state and fuel before choosing the caller.
* `Call.slot`, `Call.accepted` and `Call.exhausted` identify the stopping
  branch even when the accepted value equals the fallback.
* `series_read` identifies the stage of the prepared series reader.
  Preparing the arrays, choosing the suffix, generating tags and applying
  the final shear are outside this fragment.

The bound in `ticks_eq` uses the actual cut. `ticks_polynomial` and
`width_eq` expand the uniform fuel cap and the data-width formula.
`address_le` accounts for the input regions and relocated jumps using just
the bit lengths of the four bases and the entry PC together with n, w and p.
-/

namespace CVPRelease.ReverseRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open ScalarBounds (tapeBound ratBits)
open IntegerReverse (program before tapeBits)

open CVP.BinaryFiber CVPBase RationalChart

variable {d r D k w p H Y J : ℕ} {a : Bases} {m : Memory}
  {A : Spec.Basis D (15*d+r)} {M : Maps (15*d) r} {hk : k ≤ 15*d+r}
  {t : Fin D → ℚ} {Q : ℚ} {y : Fin (15*d+r-k) → ℤ}
  {tape : Scalar.Tape (tapeBits k w p)}

/-- The public word-level contract. Only the suffix is required at
`vec` on entry. All original suffix words, all tape tags and every other
high word outside the prefix are preserved. -/
theorem release
    (fields : Fields (levelMatrix A M J) hk t (levelWidthSq A M J hk Q) H)
    (hy : ∀ j, (y j).natAbs.size ≤ Y) (hp : 1 ≤ p)
    (hw : ∀ j, ratBits (levelWidthSq A M J hk Q j) ≤ w)
    (b : Separate a (15*d+r) k w p)
    (regs : WordsAt m 248 (header a (15*d+r) k w p))
    (rows : ∀ i : Fin k,
      let C := levelMatrix A M J
      let l := i.castLE hk
      WordsAt m (rowAt a.rows (15*d+r) k (i.val+1))
        (CenterRAM.rowWords (gsCoordinate C l t) (laterRow l (gsCoeff C l))))
    (pairs : ∀ i : Fin k, WordsAt m (a.qs+2*i.val) (qw (levelWidthSq A M J hk Q i)))
    (suffix : WordsAt m (a.vec+k) (vw y)) (tags : Pilot.B.Tagged m a.src (List.ofFn tape)) :
    let n := 15*d+r
    let q := levelWidthSq A M J hk Q
    let c := levelCenter A M J hk t y
    let z := program w p q c tape
    Runs (window a n k w p H Y) text m (ticks n k H Y p) (writes a.vec k) (fun u =>
      WordsAt u a.vec (vw (ChartBasis.concat n z y)) ∧
      Registers a n (a.rows+k*(2+2*n)) 0 w p u ∧
      WordsAt u (a.vec+k) (vw y) ∧ Pilot.B.Tagged u a.src (List.ofFn tape) ∧
      (∀ j, 256 < j → (j < a.vec ∨ a.vec+k ≤ j) → u j = m j) ∧
      (∀ i : Fin k, u (a.vec+i.val) = z i ∧
        IntegerReverse.Path w p (q i) (c i (before i z)) (Scalar.chunk tape i) (u (a.vec+i.val))) ∧
      (∑ i, IntegerReverse.usage w p q c tape i) ≤ tapeBits k w p) := by
  intro n q c z
  let x : Problem d r D k w p := ⟨A, M, J, hk, t, Q, y, tape⟩
  have input : Input x a m := by
    refine ⟨⟨fun i => ?_, pairs, suffix, tags⟩, header_iff.mp regs⟩
    rw [x.row_eq]
    exact rows i
  have g : Bounds x H Y := ⟨fields, hy, hp, hw⟩
  apply (runs (tight b H Y) g input).result
  intro u fr out
  have used := IntegerReverse.usage_le fields.positive hw hp c tape
  refine ⟨out.words, out.pointers, out.suffix, out.tags, fun j high sep =>
    kept fr high (by rw [mem_rg]; omega), fun i => ⟨out.entry i, ?_⟩, used.1.trans used.2⟩
  rw [out.entry]
  exact IntegerReverse.program_path fields.positive hw hp c tape i

variable {P : Program} {s : State} {x : Problem d r D k w p}

/-- The whole program in a host at any PC, with no bound on other
registers, the initial peak, unused addresses or trailing code. The
charge limit is the end of this fragment. -/
theorem placed_release (b : Separate a (15*d+r) k w p) (g : Bounds x H Y)
    (h : Input x a s.mem) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered text) s.pc)) :
    let n := 15*d+r
    let W := window a n k w p H Y
    let B := baseBits a s.pc
    ∃ z fuel, Execution W (s.pc+383) P s z x a H Y fuel ∧
      run P fuel s = PMF.pure z ∧ WordsAt z.mem a.vec (vw x.answer) ∧
      Schedule W P (s.pc+27) s x a H Y k fuel ∧
      fuel ≤ ticks n n H Y p ∧ z.time ≤ s.time + timeBudget B n w p H Y ∧
      z.peak ≤ max s.peak (space s.mem + spaceBudget B n w p H Y) ∧
      LinftySVP.Algorithm.LinkedBounds.PrefixBounds P s fuel W.hi (W.env 383).width ∧
      (∀ j ≤ fuel, ∀ v ∈ (run P j s).support,
        SameOutside (writes a.vec k) s.mem v.mem ∧ Static x a v.mem ∧
        (∀ l, v.mem l = s.mem l ∨ bits (v.mem l) ≤ 2 * wordBudget B n w p H Y + 1)) ∧
      ∀ extra, run P (fuel+extra) s = run P extra z := by
  intro n W B
  have layout := tight b H Y
  obtain ⟨z, fuel, place⟩ := placed layout g h live
  have e := place P code _ le_rfl
  obtain ⟨count, time, peak⟩ := e.budget g.precision
  refine ⟨z, fuel, e, e.span.run, e.result.words, e.schedule layout g h live code, count,
    time, peak, e.data.bounds, ?_, e.continue_run⟩
  intro j hj v hv
  obtain ⟨frame, stat, _⟩ := e.preserved b j hj v hv
  refine ⟨frame, stat, fun l => ?_⟩
  have word := word_le (w := w) x.hk g.precision a s.pc H Y
  exact ((e.resources layout j hj v hv).1 l).imp_right fun small =>
    small.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ word) _)

-- Fixed executable text, layout, reference arrays and meters.
#print axioms seedOps
#print axioms zeroOps
#print axioms prologue
#print axioms indexOps
#print axioms loadOps
#print axioms cursorOps
#print axioms prepare
#print axioms CenterRAM.callText
#print axioms saveOps
#print axioms nextOps
#print axioms body
#print axioms loop
#print axioms text
#print axioms rowAt
#print axioms header
#print axioms Problem.matrix
#print axioms Problem.q
#print axioms Problem.c
#print axioms Problem.rowWords
#print axioms Problem.rows
#print axioms Problem.widths
#print axioms Problem.out
#print axioms Problem.answer
#print axioms window
#print axioms packed
#print axioms seriesPart
#print axioms mixed
#print axioms checked
#print axioms width
#print axioms prologueTicks
#print axioms bodyTicks
#print axioms ticks
#print axioms baseBits
#print axioms addressBudget
#print axioms extraSpace
#print axioms charge
#print axioms wordBudget
#print axioms timeBudget
#print axioms spaceBudget

-- Invariants, actual calls, resources and end-to-end guarantees.
#print axioms text_clean
#print axioms text_size
#print axioms input_iff
#print axioms packed_input
#print axioms prologue_run
#print axioms Invariant.history
#print axioms prepare_ready
#print axioms one_step
#print axioms loop_run
#print axioms runs
#print axioms release
#print axioms image_checked
#print axioms prefix_words
#print axioms prefix_space
#print axioms placed
#print axioms execution
#print axioms Execution.schedule
#print axioms Call.scalar
#print axioms Call.slot
#print axioms Call.status_zero
#print axioms Call.accepted
#print axioms Call.exhausted
#print axioms ticks_polynomial
#print axioms width_eq
#print axioms Execution.budget
#print axioms Execution.fetch_budget
#print axioms placed_release
#print axioms series_read

-- Boundary runs and a concrete pair of ordered physical calls.
#print axioms empty_exact
#print axioms empty_cut
#print axioms zero_dimension
#print axioms full_cut
#print axioms mixed_rows
#print axioms mixed_overflow
#print axioms mixed_dirty
#print axioms mixed_placed

end CVPRelease.ReverseRAM
