module

public import LinftySVP.Implementation.MatrixParsingResources
@[expose] public section


/-! A12: the exact integer threshold formulas and their original-size
representation envelope.  The global call allocation is a finite ceiling
that W12 must cover with the actual execution's calls.  This file proves
neither reservation expectations nor that call-coverage obligation. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace LinftySVP.Implementation.ClosureThreshold
open Algorithm
open scoped ENNReal

/-- `S` is the original tagged input length, never an exponential allocation. -/
def argument (n S : ℕ) : ℕ := n+S+1

def width (n S : ℕ) : ℕ := 10000000*(argument n S)^6

end LinftySVP.Implementation.ClosureThreshold
