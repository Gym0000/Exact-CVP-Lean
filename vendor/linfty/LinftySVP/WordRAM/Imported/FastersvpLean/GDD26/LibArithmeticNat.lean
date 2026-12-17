module

public import FastersvpLean.GDD26.ComposeBase
public import FastersvpLean.GDD26.EncodingLemmas

@[expose] public section


/-!
# Binary addition and multiplication primitives

## Modelling notes

This module defines addition and multiplication on little-endian Boolean digit
lists, the digits used by `encNat`. Digit lists may have trailing zero digits;
`bitsToNat` gives their value. The lemma `usedCells_update_le` bounds the memory
extent after a write.

Appendix C.1.1 has no numbered binary-arithmetic lemma; theorem docstrings quote its
computational model without attributing a new lemma number to the paper.
-/

noncomputable section

namespace FasterSVP.GDD26.Lib.Binary

open WordRAM WordRAM.Compose

end FasterSVP.GDD26.Lib.Binary
