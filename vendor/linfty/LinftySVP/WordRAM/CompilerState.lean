module

public import LinftySVP.WordRAM.CompilerLayout
@[expose] public section


/-! # A unique source-state observation at represented instruction boundaries

This observation is fixed by the physical descriptor layout and native source
PC. Its representation theorem rules out choosing a source transition by
looking at a target run. No serialization cost is assigned to this mathematical
observation; actual input/output ABI procedures must be provided separately.
-/

noncomputable section

namespace LinftySVP.WordRAM.Compiler

open FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary.Machine

end LinftySVP.WordRAM.Compiler
