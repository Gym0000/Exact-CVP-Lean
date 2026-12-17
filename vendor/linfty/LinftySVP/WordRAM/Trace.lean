module

public import LinftySVP.WordRAM.Multiword
public import LinftySVP.WordRAM.Simulation

@[expose] public section


/-! # Deterministic arithmetic traces inside random caller programs

The ambient program can contain random instructions elsewhere. A certified
ordinary block has a pure actual execution law, exact charged time and a dense
peak bound. This avoids imposing global determinism on randomized callers.
-/

noncomputable section

namespace LinftySVP.WordRAM

open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine

end LinftySVP.WordRAM
