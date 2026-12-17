import ExactCVP.ReleaseScoreRAM
import ExactCVP.ReleaseCleanList
import ExactCVP.ReleaseBudgetGate
import ExactCVP.ReleaseTrimRAMFirst

/-!
# Charged chronological trim on resident scores

`CVPRelease.TrimRAM.release` is the memory-facing entry theorem. It chooses
one return memory and proves the exact run and log for every placement of
the same 83-instruction returning text. The `Certificate` contains the
`Runs` judgment, exact path with prefix and frame, chronological store list,
and placement theorem with a bound on actual charged time.

## Calling convention

The read-only descriptor uses 211, 214, 215 and 216 as in ScoreRAM, for
stride n, source base, row count u and score base. Registers 217 and 218
supply the provisional ID base and the dense output base. Registers 200
through 204 contain a, d, e, b and q in that order. The two natural budget
parameters are stored as integers. The margin b/q may be negative or
unreduced. The resident integer scores are e² times rational squared
distances. No rank, distinctness or parity hypothesis is needed.

`Separated` requires high addresses and separates each writable region
from the other three buffers. Input buffers may overlap. There is room
for u ID words and u*n output words. Previous contents of these regions,
the control cell and all scratch registers are unrestricted.

On return, 41 is the checked row count, 220 is the minimum (zero on empty
input), 22 is the doubled power, and 46 is the raw count minus that power.
`readIDs` and `readRows` use the same returned count. Overflow keeps the
provisional ID stores in scratch and leaves the entire payload area intact.

## Interfaces and bounds

* `index_contract` gives the index-only run. `gather_exact` accepts any
  in-range ID list of length at most u, including repeated IDs.
* `trim_contract` gives the compositional run for any sufficient window.
  `trim_correct` gives a full certificate at an explicit data width.
  `from_memory` works for arbitrary signed tables without a metric premise.
* `trim_accesses`, `trim_stores`, `Certificate.score_reads` and `copy_events` describe
  every indirect instruction and its position in the caller's execution.
* `tick_bound` bounds steps by (u+1)*(16*n+5*(a+18*d)+32). `price_bound`
  pays for the operand, pointer and PC widths. `footprint_card` counts
  34 low cells, u ID slots and exactly the checked payload length.
* `empty_run`, `zero_stride`, `huge_overflow` and the theorems in `Test`
  cover empty and signed data, ties, both equalities, overflow, negative
  margins, noncanonical fractions, and a nonzero d.
-/

namespace CVPRelease.TrimRAM

#print axioms minimumText
#print axioms powerText
#print axioms scanText
#print axioms cutText
#print axioms indexText
#print axioms gatherText
#print axioms trimText
#print axioms trimProgram
#print axioms clean
#print axioms size
#print axioms index_contract
#print axioms gather_exact
#print axioms trim_exact
#print axioms trim_contract
#print axioms trim_placed
#print axioms from_memory
#print axioms checked_from_memory
#print axioms represents_keys
#print axioms Represents.checked_eq
#print axioms Result.cutoff
#print axioms tick_bound
#print axioms price_bound
#print axioms footprint_card
#print axioms footprint_bound
#print axioms trim_accesses
#print axioms trim_stores
#print axioms scan_events
#print axioms Certificate.score_reads
#print axioms copy_events
#print axioms trim_correct
#print axioms release
#print axioms Test.boundary
#print axioms Test.signed_run
#print axioms Test.overflow_run
#print axioms Test.negative_run
#print axioms Test.doubling_run
#print axioms empty_run
#print axioms zero_stride
#print axioms huge_overflow
#print axioms negative
#print axioms no_payload

end CVPRelease.TrimRAM
