import ExactCVP.ReleaseCenterBits
import ExactCVP.ReleaseScalarLoop
import RSA.RAM.Lib.Scalar.Normalize
import ExactCVP.ReleaseCenterRAMCoordinate
import ExactCVP.ReleaseCenterRAMBoundary
import ExactCVP.ReleaseCenterRAMExhausted

/-!
# A fixed RAM center for one conditional Gaussian

* `release` takes the contiguous word arrays, uses the tight window, and
  physically returns a reduced rational in 222 and 223. The caller places
  n in 248, the offset address in 249 and the coordinate address in 250.
  Registers 220, 221, 224 and 225 and the caller's high memory survive.
* `raw_run` stops at the unreduced fraction in 20 and 21. `runs` accepts
  a larger caller window. `placed` and `execution` certify the charged
  run at arbitrary PC with prefix frames and a sparse peak bound.
* `level_runs` specializes to a reachable history and `geometric_runs`
  relates the returned fraction to the real geometric chart.
* `level_call` consumes a scalar tape immediately after the center.
  `program_call` and `program_placed` use the selected chunk of a whole
  reverse tape. The caller gathers the current row and state and sets
  the squared width, precision and cursor before the combined call.

With B = Y + H + (n+1)H + n + 1, the center takes at most 25n + 12B + 45
instructions. The address contribution to operand width is independent
of caller code size. If d includes that address contribution and two
environment bits, each changed word fits d+1 bits. The peak increase
over entry memory is bounded by 17(d+11), with the old peak retained.
The time charge includes relocated jump targets.
-/

namespace CVPRelease.CenterRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open CVPBase.Distance (clear)
open LinftySVP.Algorithm (init step_deterministic deterministicState run_add run_halted)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.WordRAM.Compiler (InstructionBounds)
open GaussRAM (relocate Aligned PriceTrace)

variable {n H Y row vec i : ℕ} {a : ℚ} {f : Fin n → ℚ} {x : Fin n → ℤ}
  {W : Window} {m u : Memory}

/-- Public array interface. There is no request for a free work buffer,
a common denominator, a gcd, or an initial bound on the rest of memory. -/
theorem release (ha : Spine.Fits H a) (hf : ∀ j, Spine.Fits H (f j))
    (hx : ∀ j, (x j).natAbs.size ≤ Y) (hr : 256 < row) (hv : 0 < n → 256 < vec)
    (count : m 248 = (n : ℤ)) (base : m 249 = (row : ℤ)) (coords : m 250 = (vec : ℤ))
    (fields : WordsAt m row (rowWords a f)) (entries : WordsAt m vec (vw x)) :
    let c := a - ∑ j, (x j : ℚ) * f j
    Runs (window row vec n H Y) text m (ticks n H Y) writes (fun u =>
      WordsAt u 222 (qw c) ∧ Output c (width n H Y) u ∧
      u 220 = m 220 ∧ u 221 = m 221 ∧ u 224 = m 224 ∧ u 225 = m 225 ∧
      (∀ j, 240 ≤ j → j ≠ 256 → u j = m j) ∧
      WordsAt u row (rowWords a f) ∧ WordsAt u vec (vw x)) := by
  have h := resident_iff.mpr ⟨count, base, coords, fields, entries⟩
  have b := tight ha hf hx hr hv
  intro c
  apply (runs b h).result
  intro u fr out
  exact ⟨out.words, out, protected_cells fr 220 (by decide), protected_cells fr 221 (by decide),
    protected_cells fr 224 (by decide), protected_cells fr 225 (by decide),
    fun j _ _ => protected_cells fr j (by omega), (resident_iff.mp (h.frame b fr)).2.2.2⟩

/-- The caller length pays for the placed jumps. Data operands fit the
tight width plus the local address bits and the environment's two bits.
Every prefix preserves the resident arrays, even on dirty entry. -/
theorem placed_release {P : Program} {s : State}
    (ha : Spine.Fits H a) (hf : ∀ j, Spine.Fits H (f j))
    (hx : ∀ j, (x j).natAbs.size ≤ Y) (hr : 256 < row) (hv : 0 < n → 256 < vec)
    (data : Resident s.mem row vec a f x) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered text) s.pc)) :
    let c := a - ∑ j, (x j : ℚ) * f j
    let win := window row vec n H Y
    let d := width n H Y + addressBits win.hi + 2
    ∃ z k, Execution win P.length P s z n H Y c k ∧
      run P k s = PMF.pure z ∧ z.mem 222 = c.num ∧ z.mem 223 = (c.den : ℤ) ∧
      k ≤ 25*n + 12*(Y + H + (n+1)*H + n + 1) + 45 ∧
      LinftySVP.Algorithm.LinkedBounds.PrefixBounds P s k win.hi d ∧
      z.time ≤ s.time + win.unit P.length * k ∧
      z.peak ≤ max s.peak (space s.mem + 17*(d+11)) ∧
      (∀ j ≤ k, ∀ v ∈ (run P j s).support, SameOutside writes s.mem v.mem ∧
        Resident v.mem row vec a f x ∧
        ∀ addr, v.mem addr = s.mem addr ∨ bits (v.mem addr) ≤ d+1) ∧
      ∀ extra, run P (k+extra) s = run P extra z := by
  intro c win d
  have b := tight ha hf hx hr hv
  obtain ⟨z, k, e⟩ := execution b data live code
  have env : (win.env 0).width = d := by
    simp only [Window.env, Nat.max_zero]
    rfl
  refine ⟨z, k, e, e.span.run, e.result.num, e.result.den, e.count.trans_eq (ticks_eq ..),
    ?_, e.span.time, ?_, ?_, e.continue_run⟩
  · rw [← env]
    exact e.data.bounds
  · rw [← env]
    exact e.peak
  · intro j hj v hv
    have fr := e.stores.frame j hj v hv
    refine ⟨fr, data.frame b fr, ?_⟩
    rw [← env]
    exact e.word code j hj v hv

-- Fixed texts, program size and meters.
#print axioms beginOps
#print axioms indexOps
#print axioms factorOps
#print axioms denBody
#print axioms denLoop
#print axioms resetOps
#print axioms clearOps
#print axioms termOps
#print axioms numBody
#print axioms numLoop
#print axioms subtractOps
#print axioms rawText
#print axioms orient
#print axioms RSA.RAM.Lib.Scalar.normCore
#print axioms returnOps
#print axioms normalize
#print axioms text
#print axioms ScalarLoop.text
#print axioms callText
#print axioms image
#print axioms slot
#print axioms text_size
#print axioms call_size
#print axioms rawTicks
#print axioms width
#print axioms ticks
#print axioms charge
#print axioms levelTicks
#print axioms callTicks
#print axioms window
#print axioms rowWords
#print axioms chunkInput
#print axioms chunkBase

-- Mathematical specifications and proof-side checks.
#print axioms decoded
#print axioms scanWrites
#print axioms writes
#print axioms callWrites
#print axioms doneSet
#print axioms prodAt
#print axioms sumAt
#print axioms text_clean
#print axioms call_clean
#print axioms flow_checked
#print axioms checked_prefix
#print axioms resident_iff

-- Correctness, write confinement, charges and reachability.
#print axioms den_run
#print axioms num_run
#print axioms raw_run
#print axioms normalize_eq
#print axioms normalize_run
#print axioms writes_allowed
#print axioms runs_fraction
#print axioms runs
#print axioms prepare
#print axioms release
#print axioms product_size
#print axioms Execution.word
#print axioms placed
#print axioms execution
#print axioms placed_release
#print axioms level_runs
#print axioms level_placed
#print axioms geometric_runs
#print axioms call_allowed
#print axioms level_call
#print axioms call_placed
#print axioms program_call
#print axioms program_placed
#print axioms empty_span
#print axioms empty_negative
#print axioms negative_noncoprime
#print axioms zero_overlap
#print axioms exhausted_call

end CVPRelease.CenterRAM

