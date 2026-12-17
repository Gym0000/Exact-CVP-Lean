import ExactCVP.ReleaseMeter
import ExactCVP.Base
import Mathlib
import ExactCVP.ReleaseBudgetGateDraw
import ExactCVP.ReleaseBudgetGateTests

/-!
# Fixed RAM budget gate for the dense release branch

* `firstGate` consumes cells 200–205 (rank, h, q, lengths, measured pairs).
  It returns the first decision at 210 and the signed balance at 212.
* `secondGate` preserves those cells. On a positive first decision,
  cell 206 points to the aggregate tile count above 256. The final decision
  is returned at 211. All boolean words are either zero or one.
* `gate` executes both fragments consecutively. Its only other writes are
  within 20–29 and the compiler control cell 256. It needs no initialized
  scratch. `gate_correct` chooses one instruction count and final memory
  before quantifying over the caller's program, entry point and counters.

For separated calls see `first_run`, `second_run`, `first_placed` and
`second_placed`. For a host-supplied group counter see `withCounter_run`.
The actual draw instantiations are `draw_run` and `draw_withCounter_run`.
`gate_agreement` gives the direct Compose.Runs contract, `gate_any_size`
chooses a sufficient window, and `reject_without_read` has no count premise.
-/

namespace CVPRelease.BudgetGate
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

theorem first_size : (lowered firstGate).size = 22 := rfl
theorem second_size : (lowered secondGate).size = 27 := rfl
theorem gate_size : (lowered gate).size = 49 := rfl

/-- The polynomial uses only the rank, data width, width of the pointer
register when used, and the *entry* PC width. Nine bits cover the fixed
bank and six extra bits cover the 49 instructions of the placed gate. -/
def bitTime (n B R P : ℕ) := timeBound n B (9+R) (P+6)

def pointerWidth (pass : Bool) (p : ℕ) := if pass then addressBits p else 0

private theorem plus_width (x k b : ℕ) (bound : k < 2^b) :
    addressBits (x+k) ≤ addressBits x + b := by
  have hx : x < 2^addressBits x := Nat.size_le.mp le_rfl
  apply Nat.size_le.mpr
  rw [pow_add]
  have a : 1 ≤ 2^addressBits x := Nat.two_pow_pos _
  have c : 1 ≤ 2^b := Nat.two_pow_pos _
  nlinarith

private theorem endpoint_width (pass : Bool) (p : ℕ) :
    addressBits (endpoint pass p) ≤ 9 + pointerWidth pass p := by
  cases pass with
  | false => exact show addressBits 257 ≤ 9 by decide
  | true =>
    change addressBits (p+1) ≤ 9 + addressBits p
    have := plus_width p 1 1 (by decide)
    omega

private theorem time_mono {n b c a r l q : ℕ} (w : b ≤ c) (h : a ≤ r) (pc : l ≤ q) :
    timeBound n b a l ≤ timeBound n c r q := by
  unfold timeBound
  apply Nat.mul_le_mul_right
  exact Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) 2)

variable {w : Window} {d : Request} {m : Memory} {B p t : ℕ}

theorem dataWidth_le (fit : d.Fits B) (count : d.pass = true → Measured w B m p t) :
    d.dataWidth t ≤ B := by
  have h := Nat.size_le.mpr fit.h
  have q := Nat.size_le.mpr fit.q
  have u := Nat.size_le.mpr fit.u
  have v := Nat.size_le.mpr fit.v
  have pairs := Nat.size_le.mpr fit.pairs
  unfold Request.dataWidth
  split
  · next ok => have := Nat.size_le.mpr (count ok).width; omega
  · omega

/-- Same-run certificate. The final memory and actual returning instruction
count apply at every placement. The last conjunct excludes *all* accesses
above 256 if the pair test failed, including effective load addresses.
The successful branch pays for the pointer and count at their bit widths. -/
theorem gate_correct (r : Room w d.n B) (fit : d.Fits B) (i : d.AtInput m)
    (count : d.pass = true → Measured w B m p t) :
    ∃ (u : Memory) (k : ℕ), Steps w gate m u k ∧ k ≤ 10*d.n+36 ∧ Output d t m u ∧
      SameOutside writes m u ∧ PrefixIn gate m k writes ∧
      ∀ (P : Program) (s : State), s.mem = m → s.halted = false →
        At P s.pc (fragment ctl (lowered gate) s.pc) →
        ∃ z : State, z.mem = u ∧ z.pc = s.pc+49 ∧ z.halted = false ∧
          run P k s = PMF.pure z ∧ Span w z.pc P s z k ∧ WritePrefix P s k writes ∧
          z.time ≤ s.time + bitTime d.n B (pointerWidth d.pass p) (addressBits s.pc) ∧
          AccessBelow P s k (endpoint d.pass p) ∧
          (d.pass = false → ∀ a, 256 < a →
            AtSteps P k s (fun mem op => a ∉ memoryAddresses mem op)) := by
  have addr : endpoint d.pass p ≤ w.hi := by
    cases flag : d.pass with
    | false => exact r.bank
    | true => exact (count flag).low
  have width := dataWidth_le fit count
  have room := (Nat.add_le_add_right (Nat.add_le_add_left width d.n) 10).trans r.width
  obtain ⟨u, k, path, le, out, fr, pre⟩ :=
    gate_any_size fit.hmin fit.qmin i (p := p) (t := t)
      (fun ok => ⟨(count ok).high, (count ok).toCountAt⟩)
  rw [ticks_eq] at le
  refine ⟨u, k, widenSteps addr room path, le, out, fr, pre, ?_⟩
  intro P s hm live placed
  obtain ⟨z, mem, pc, running, span⟩ := path s hm
  have paid := span P live placed z.pc pc.ge
  have seen : AccessBelow P s k (endpoint d.pass p) := span_access paid
  rw [gate_size] at pc
  have pcWidth : addressBits z.pc ≤ addressBits s.pc + 6 := by
    rw [pc]
    exact plus_width _ 49 6 (by decide)
  refine ⟨z, mem, pc, running live, paid.run, widenSpan addr room paid,
    pre P s hm live placed, ?_, seen, ?_⟩
  · exact (span_time paid le).trans (Nat.add_le_add_left
      (time_mono width (endpoint_width d.pass p) pcWidth) _)
  · intro fail a high
    apply seen.excludes
    rw [fail]
    exact high

#print axioms powerLoop
#print axioms checkTiles
#print axioms firstGate
#print axioms secondGate
#print axioms gate
#print axioms first_clean
#print axioms second_clean
#print axioms gate_clean
#print axioms first_size
#print axioms second_size
#print axioms gate_size
#print axioms withCounter_clean
#print axioms counts_of_frame
#print axioms widenRuns
#print axioms Execution.runs
#print axioms Request.Ready.agreement
#print axioms power_run
#print axioms gate_correct
#print axioms Request.Result.exact
#print axioms Request.Result.no_tiles
#print axioms Request.Result.full
#print axioms Request.Result.at_quota
#print axioms Request.Result.at_limit
#print axioms Request.Result.too_many
#print axioms Request.Result.too_costly

end CVPRelease.BudgetGate
