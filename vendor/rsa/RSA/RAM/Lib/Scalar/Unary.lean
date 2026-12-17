module

public import RSA.RAM.Lib.Scalar.IO
public import RSA.RAM.Lib.Scalar.Spec

/-! The one-source ABI shared by integer normalization and extended gcd. -/

public section

namespace RSA.RAM.Lib.Scalar

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.Machine.Primitives

theorem zzMeter_width (x y : ℤ) : bits x ≤ zzMeter (x,y) ∧ bits y ≤ zzMeter (x,y) := by
  change x.natAbs.size ≤ x.natAbs.size + 1 + (y.natAbs.size + 1) ∧
    y.natAbs.size ≤ x.natAbs.size + 1 + (y.natAbs.size + 1)
  omega

end RSA.RAM.Lib.Scalar
