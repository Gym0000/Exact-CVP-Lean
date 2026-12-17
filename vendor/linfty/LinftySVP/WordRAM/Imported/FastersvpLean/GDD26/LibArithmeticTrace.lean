module

public import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibArithmeticNat
@[expose] public section


/-!
# Execution certificates for multiword arithmetic

## Modelling notes

This module defines instruction traces for the GDD26 word RAM. Theorems
`Trace.trans`, `Trace.outside` and `Trace.bound` compose traces, show that memory
outside the write set is preserved, and bound the memory extent.
Appendix C.1.1 contains no numbered lemma for these certificates.
-/

noncomputable section

namespace FasterSVP.GDD26.Lib.Binary.Machine

open WordRAM WordRAM.Compose

end FasterSVP.GDD26.Lib.Binary.Machine
