module

public import LinftySVP.WordRAM.Trace

@[expose] public section


/-! # Reusable returning Word-RAM calls and random composition

The same certificate packages fixed target text, a stopping distribution and
actual word time/dense peak. Arbitrary caller continuations are part of the
correctness statement. Deterministic arithmetic traces and genuine fair-bit
instructions use this common interface.
-/

noncomputable section

namespace LinftySVP.WordRAM

open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine

namespace Body

end Body

namespace Call

end Call
end LinftySVP.WordRAM
