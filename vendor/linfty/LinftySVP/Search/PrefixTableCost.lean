module

public import LinftySVP.Algorithm.Model
@[expose] public section


/-!
# Charged array operations for prefix tables

These are fixed instruction blocks in the published log-cost sparse RAM. They
operate on pointers already stored in memory, preserve every cell outside their
scratch registers and destination, and charge reads, arithmetic, writes and halt.
They do not assert that the whole table builder has already been compiled.
-/

namespace LinftySVP.Search

open Algorithm

noncomputable section

/-- An address and its nonnegative integer pointer have the same bit length. -/
@[simp] theorem bits_natCast (a : ℕ) : bits (a : ℤ) = addressBits a := by
  simp [bits, FasterSVP.RAM.bits, addressBits, FasterSVP.RAM.bitsN]

/-! ## A complete runtime release loop

This fixed program releases a contiguous owned buffer. Its length and address
are read from memory, rather than unrolled into program text. Register 0 is the
exclusive end pointer, register 1 the number of remaining cells, register 2 is
zero and register 3 is one. The owned buffer starts at address at least four.
The downward traversal makes both counters decrease, so releasing the entire
buffer does not increase the caller's recorded peak, even transiently.
-/

/-! ## Operation counts of the materialized query

These counters follow the *actual pruned recursion* of the packed query. They
are finite-algorithm counts, not replacements for `instructionCost` or claims
that the entire tree traversal has been compiled to RAM. In particular, the
RAM blocks above still need an address-layout and control-flow refinement.
-/

namespace PackedQueryTree

end PackedQueryTree

/-! ## Shape-determined construction counts

The scan performs one scalar addition for every cell, including adding zero
to the first row. These recurrences count exactly those scalar additions in
`sumAll` and `suffixSums`, independently of the stored count values. Allocation,
record processing and RAM control-flow remain distinct obligations.
-/

namespace FiniteTable

end FiniteTable

namespace PackedQueryTree

end PackedQueryTree

/-! ## Compiled deterministic control flow

This closed syntax is a proof device for assembling load/store arithmetic and
positive branches. It contains no arbitrary function or free callback. Each
conditional compiles to real jumps, using cell 7 as its constant-one register.
-/

namespace TableRAM

namespace Code

end Code

namespace QueryLayout

end QueryLayout

end TableRAM

end

end LinftySVP.Search
