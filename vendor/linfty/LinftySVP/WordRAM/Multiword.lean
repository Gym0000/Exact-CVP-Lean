module

public import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileRegister
@[expose] public section


/-!
# A closed, charged multiword arithmetic kernel

The bodies below are fixed instruction text. They read runtime descriptors and
iterate over arbitrary-length binary arrays. Physical words store bits, lengths
and addresses; no whole represented operand is squeezed into one physical word.

All range, scratch and allocation facts of the imported arithmetic are collected
at this boundary. Full addition and multiplication are exported, not modular
low-word arithmetic. A bounded contiguous bump arena avoids historical-log scans.
-/

noncomputable section

namespace LinftySVP.WordRAM.Multiword

open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile

end LinftySVP.WordRAM.Multiword
