import ExactCVP.ReleaseRegimeCode
import ExactCVP.ReleaseSetupCounters
import ExactCVP.ReleaseBranchBoundary
import ExactCVP.ReleaseBranchExact

/-!
# Fixed physical test for entering the main regime

The entry point is `CVPRelease.Branch.branchText`. Supply the original rank
in 200 and the schedule divisor (at least 100000) in 201. The text returns at the following
instruction with a Boolean in 30. For positive ranks it leaves the seven
parameters in 31 through 37, even when the flag is zero. In order, these
are the logarithm, padding, height, hot size, label count, cold size and block size.

* `branch_run` is the compositional run law in a caller's window.
* `run_fixed` chooses a concrete window, with no caller capacity assumptions.
* `branch_exact` exposes the exact clock, frame and placement-independent write prefix.
* `branch_live` applies these results to an arbitrary running caller.
* `route_enter` and `route_run` dispatch to caller-supplied continuations.

The two budget functions `ticks` and `width` are linear in binary lengths.
`charge` prices the absolute jump targets at the caller's placement.
-/

namespace CVPRelease.Branch

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot labels cold)
open Regime (logarithm pad height)

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {n : ℕ} {c : Schedule} {m : Memory} {P : Program} {s : State}

/-- A caller may use the exact clock as the instruction budget. The flag
and preservation of the complete input bank are explicit in this version. -/
theorem run_exact (qmin : 100000 ≤ c.q) (rank : m 200 = (n : ℤ)) (q : m 201 = (c.q : ℤ)) :
    Runs (window n c.q) branchText m (exactTicks c n) writes (fun u =>
      u 30 = ((Regime.main c n).toNat : ℤ) ∧
      (Regime.main c n = true → Values c n u) ∧
      ∀ i, 200 ≤ i → i ≤ 255 → u i = m i) := by
  obtain ⟨u, _, path, _, val, fr, pre⟩ :=
    branch_exact (W := window n c.q) (show 256 < 257 by decide)
      (by simp [Window.env, window]; omega) qmin rank q
  exact ⟨u, _, path, le_rfl, ⟨val.flag, val.accepted, fun _ => preserved fr⟩, fr, pre⟩

/-- Exact placement theorem, including the physical time and operand bounds
in `Span`. `ArithmeticPrefix` checks direct register access, positive divisors
and the absence of underflow in both natural predecessors.
No hypothesis is imposed on the initial scratch or compiler control word. -/
theorem branch_live (qmin : 100000 ≤ c.q)
    (rank : s.mem 200 = (n : ℤ)) (q : s.mem 201 = (c.q : ℤ)) (live : s.halted = false)
    (placed : At P s.pc (fragment ctl (lowered branchText) s.pc)) :
    ∃ z, z.pc = s.pc + 68 ∧ z.halted = false ∧
      Span (window n c.q) z.pc P s z (exactTicks c n) ∧
      exactTicks c n ≤ 7*n.size + 61 ∧ z.time ≤ s.time + charge n c.q z.pc ∧
      ArithmeticPrefix P s (exactTicks c n) ∧ WritePrefix P s (exactTicks c n) writes ∧
      (∀ j ≤ exactTicks c n, ∀ t ∈ (run P j s).support, SameOutside writes s.mem t.mem) ∧
      SameOutside writes s.mem z.mem ∧ Result c n z.mem := by
  obtain ⟨u, checked, steps, budget, val, frame, pre⟩ :=
    branch_exact (W := window n c.q) (show 256 < 257 by decide)
      (by simp [Window.env, window]; omega) qmin rank q
  obtain ⟨z, mem, pc, running, span⟩ := steps s rfl
  have paid := span P live placed z.pc pc.ge
  have writesOK := pre P s rfl live placed
  obtain ⟨_, _, _, _, arithmetic⟩ := checked P s rfl live placed
  refine ⟨z, by rw [pc, code_size], running live, paid, by rwa [ticks_eq] at budget,
    ?_, arithmetic.valid, writesOK, writesOK.frame, mem.symm ▸ frame, mem.symm ▸ val⟩
  rw [charge_eq]
  exact paid.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ budget) _)

/-- Machine-clock checks on both sides of the change in binary length,
on zero, and on a large accepted rank. -/
theorem test_clocks (h : ℕ) :
    let d : Schedule := ⟨h, 100000⟩
    exactTicks d 0 = 4 ∧ exactTicks d 4 = 71 ∧ exactTicks d 5 = 78 ∧
    exactTicks d (2^128) = 957 := by
  change exactTicks ⟨0,100000⟩ 0 = 4 ∧ exactTicks ⟨0,100000⟩ 4 = 71 ∧
    exactTicks ⟨0,100000⟩ 5 = 78 ∧ exactTicks ⟨0,100000⟩ (2^128) = 957
  decide

#print axioms branchText
#print axioms routeText
#print axioms Setup.sizeText
#print axioms Regime.main
#print axioms ticks
#print axioms width
#print axioms window
#print axioms charge
#print axioms exactTicks
#print axioms direct_fragment
#print axioms address_range
#print axioms ArithmeticPrefix.access
#print axioms ArithmeticPrefix.divisor
#print axioms zero_run
#print axioms branch_run
#print axioms branch_exact
#print axioms run_fixed
#print axioms run_exact
#print axioms branch_live
#print axioms branch_placed
#print axioms route_enter
#print axioms route_run
#print axioms test_clocks

end CVPRelease.Branch
