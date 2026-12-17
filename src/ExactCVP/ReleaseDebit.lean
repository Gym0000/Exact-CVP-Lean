import ExactCVP.ReleaseTileCount
import ExactCVP.ReleaseBudgetGate
import ExactCVP.ReleaseMeter
import ExactCVP.ReleaseSetupCounters
import ExactCVP.ReleaseDebitSequenceTests

/-!
# Physical online debits for the dense CVP traversal

Use `seed` once after BudgetGate's first decision. On a positive bit the
caller visits groups in its own order. Each time it has placed the two
independently deduplicated cardinalities in 235 and 22, call `program`.
The rank, h and third dimension are 132, 133 and 134. Credit is in 135.
Proceed on 136 = 1 and stop on 136 = 0. Register 137 reports the attempted
price on either path. The seed handles the empty traversal as well.

* `debit` gives the returning RAM contract with the physical intermediates.
  `correct` fixes the time in steps and output memory before relocation.
  `certify` supports larger caller windows. `planted` includes the real clock.
* `execute` interleaves actual calls with supplied caller transitions.
  `Trace.prefix_balance`, `Trace.first_overrun`, `Trace.abort_suffix` and
  `Trace.account` give the prefix and stopping laws. `Trace.cost` sums the
  charges of the debit calls separately from the caller's work.
* `from_gate` composes from the signed first-gate result in one program.
  `Online.meter` and `draw_agreement` compare the final bit to the meter.
  Neither the initial bank nor a debit call requires a row array.
-/

namespace CVPRelease.Debit

open CVP.BlockSearch BudgetGate
open CVP.Parameters (Schedule)
open TileCount (Rows volume side countBits)
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {c : Schedule} {n v a b Q : ℕ} {m : Memory} {P : Program} {s : State}

/-- The two power words, rounded counts, volume, price and exact updates
belong to a single run. Only the six input words are constrained. -/
theorem debit (i : Input c n v (a,b) Q m) :
    let T : ℕ := 2 ^ CVP.Parameters.block n
    let cost := Meter.tile c n * TileCount.volume n v (a,b)
    Runs (window c n v (a,b) Q) program m (2*n + 33) footprint (fun u =>
      u 25 = (T : ℤ) ∧ u 21 = (Meter.tile c n : ℤ) ∧
      u 27 = (blocks a T : ℤ) ∧ u 28 = (blocks b T : ℤ) ∧ u 29 = (blocks v T : ℤ) ∧
      u 31 = (volume n v (a,b) : ℤ) ∧ u 137 = (cost : ℤ) ∧
      (cost ≤ Q → u 136 = 1 ∧ u 135 = ((Q-cost : ℕ) : ℤ) ∧ u 135 + u 137 = (Q : ℤ)) ∧
      (Q < cost → u 136 = 0 ∧ u 135 = (Q : ℤ) ∧ u 135 < u 137) ∧
      Input c n v (a,b) (remaining Q cost) u) := by
  intro T cost
  obtain ⟨u, j, call⟩ := correct i
  have h := call.result
  exact ⟨u, j, call.path, call.ticks, ⟨h.length, h.tile, h.mid, h.diff, h.depth,
    h.count, h.cost, h.paid, h.rejected, call.next_input⟩, call.frame, call.writes⟩

/-- Here p is the width of the entry PC. It accounts for charged branch
targets and is constant at any fixed call site. -/
theorem polynomial (n B p : ℕ) :
    timeBound n B p = (49 + 3*p + (n + 4*B + p + 33)^2) * (2*n + 33) := by
  rw [timeBound_eq, show 1 + 3*(9+p+7) = 49+3*p by omega,
    show n+4*(B+1)+10+(9+p+7)+2+1 = n + 4*B + p + 33 by omega]

/-- All relocation, prefix, address and price guarantees apply to the same
physical path. The initial time and peak, other cells, text before the entry
and continuation after the return are arbitrary. -/
theorem planted (i : Input c n v (a,b) Q s.mem) (live : s.halted = false)
    (placed : At P s.pc (fragment ctl (lowered program) s.pc)) :
    let B := width c v (a,b) Q
    let p := addressBits s.pc
    ∃ (j : ℕ) (z : State), Call c n v (a,b) Q s.mem z.mem j ∧
      j ≤ 2*n + 33 ∧ z.pc = s.pc + 42 ∧ z.halted = false ∧ run P j s = PMF.pure z ∧
      Span (window c n v (a,b) Q) z.pc P s z j ∧
      SameOutside footprint s.mem z.mem ∧ PrefixIn program s.mem j footprint ∧
      WritePrefix P s j footprint ∧ Preserved P s j ∧ AccessBelow P s j 257 ∧
      z.time - s.time ≤ unitPrice n B p * j ∧
      AtSteps P j s (fun mem op => instructionCost mem op ≤ timeBound n B p) ∧
      z.time ≤ s.time + (49 + 3*p + (n + 4*B + p + 33)^2) * (2*n + 33) := by
  intro B p
  obtain ⟨j, z, h, pc, running, path, span, wp, keep, seen, clock⟩ :=
    program_placed i live placed
  have cost := physical_cost span pc h.ticks
  rw [polynomial] at clock
  exact ⟨j, z, h, h.ticks, pc, running, path, span, h.frame, h.writes, wp, keep, seen,
    cost.1, cost.2.2, clock⟩

#print axioms program
#print axioms seed
#print axioms clean
#print axioms seed_clean
#print axioms size
#print axioms seed_size
#print axioms mem_footprint
#print axioms charge_bits
#print axioms program_run
#print axioms certify
#print axioms correct
#print axioms debit
#print axioms polynomial
#print axioms planted
#print axioms seed_placed
#print axioms execute
#print axioms Trace.compose
#print axioms Trace.prefix_balance
#print axioms Trace.first_overrun
#print axioms Trace.abort_suffix
#print axioms Trace.account
#print axioms Trace.cost
#print axioms Online.meter
#print axioms Online.balance
#print axioms Online.same_as_gate
#print axioms from_gate
#print axioms draw_agreement
#print axioms draw_cost
#print axioms Tests.dirty_placement
#print axioms Tests.two_paid_then_stop

end CVPRelease.Debit
