module

public import LinftySVP.Algorithm.Specification
public import LinftySVP.Preprocessing.RoundingArithmetic
@[expose] public section


/-!
# Exact variable-length Word-RAM simulation

One source transition can execute a random, variable number of instructions.
The same stopping kernel carries the probability law, instruction count and
actual physical peak. The continuation identity is an obligation about the
fixed target instruction list, not a new macro instruction or oracle.

This layer never raises a source execution length to a polynomial power.
Polynomial overhead belongs to the bound of ONE segment.
-/

noncomputable section

namespace LinftySVP.WordRAM

namespace W
end W

namespace Backend

end Backend
end LinftySVP.WordRAM
