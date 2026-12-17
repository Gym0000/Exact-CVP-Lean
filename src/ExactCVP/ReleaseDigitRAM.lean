import ExactCVP.ReleaseBacksolveTiny
import ExactCVP.ReleaseEdge
import ExactCVP.ReleaseDigitRAMAccess
import ExactCVP.ReleaseDigitRAMBoundary
import ExactCVP.ReleaseDigitRAMReturn

/-!
# Generating the signed offsets of a mixed-radix leaf on the log-cost RAM

The fixed 24-instruction `text` reads n, a and the destination from 210,
211 and 212. It returns the product in 220 and writes n consecutive signed
words. Its entire additional footprint consists of 20 through 27 and 256.
`release` links a composable call and a placed deterministic execution with
the same final memory. `first` and `reuse` use one window for enumeration.

`Execution.indirect_iff` identifies the only indirect accesses, at ticks
15*i+14. `before_return` proves that every earlier PC is in the fragment.
`Resources` includes the sum of real instruction prices, a sparse peak bound
and magnitude bounds on all operands and all newly written words.

`Output.solve_eq`, `Output.leaf`, `Output.wrapped` and `enumeration` describe
mathematical consumers of the array. The charged machine call ends before
the reverse solve. `Test` contains boundary runs and a nonzero placement.
-/

namespace CVPRelease.DigitRAM

open LinftySVP.Algorithm (State Program run)
open LinftySVP.Algorithm.Structured (At SameOutside)
open RSA.RAM.Lib (PrefixIn)
open RSA.RAM.Lib.Compose (Runs)

variable {out n a : ℕ} {P : Program} {s : State}

/-- A single return witness at any placement. No conditions on the initial
scratch, output words, control, clock, peak, or unrelated memory are needed. -/
theorem release (sep : Separate out n) (args : Args out n a s.mem)
    (live : s.halted = false) (code : At P s.pc (program s.pc)) :
    ∃ z : State,
      Execution (machineWindow out n a) (s.pc+24) out n a P s z ∧
      Resources out n a P s z ∧
      Runs (machineWindow out n a) text s.mem (ticks n) (writes out n)
        (fun u => u = z.mem ∧ Output out n a u) ∧
      Output out n a z.mem ∧ z.pc = s.pc+24 ∧ z.halted = false ∧
      run P (15*n+10) s = PMF.pure z ∧
      z.time ≤ s.time + tickPrice out n a (s.pc+24) * (15*n+10) ∧
      PrefixIn text s.mem (ticks n) (writes out n) ∧
      (∀ j < ticks n, ∀ v ∈ (run P j s).support,
        v.halted = false ∧ s.pc ≤ v.pc ∧ v.pc < s.pc+24) ∧
      ∀ j ≤ ticks n, ∀ v ∈ (run P j s).support, SameOutside (writes out n) s.mem v.mem := by
  obtain ⟨z, e⟩ := execution sep args live code
  exact ⟨z, e, e.resources sep args live code, e.asRun, e.result, e.next, e.live,
    e.deterministic, e.bounds.2, e.pre, before_return sep args live code, e.preserved⟩

#print axioms initOps
#print axioms radixOps
#print axioms digitOps
#print axioms storeOps
#print axioms advanceOps
#print axioms body
#print axioms text
#print axioms program
#print axioms clean
#print axioms ticks
#print axioms release
#print axioms placed
#print axioms from_memory
#print axioms changed_word
#print axioms Execution.indirect_iff
#print axioms contract
#print axioms first
#print axioms reuse
#print axioms Output.solve_eq
#print axioms Output.leaf
#print axioms Output.wrapped
#print axioms enumeration

end CVPRelease.DigitRAM
