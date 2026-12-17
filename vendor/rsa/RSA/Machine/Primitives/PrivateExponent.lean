module

public import RSA.Verify.PrivateExponent
public import LinftySVP.Layered.Impl.ReduceBasis.Bezout
public import RSA.Machine.Primitives.Literal
meta import LinftySVP.Layered.Impl.ReduceBasis.Bezout

/-! A returning RSA private-exponent fragment. Registers 10, 11, 12 are the
read-only arguments. Register 13 receives the least positive inverse. -/

public section

namespace RSA.Machine.Primitives

open LinftySVP LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl
open Kit
open RSA.Spec (phi)
open RSA.Verify (Std privExpCompute)

/-- Compute φ in 21 and move e to 20. The literal one also serves the copy. -/
@[expose] def prepare : Ops :=
  [.const r[14] 1, .sub r[20] r[10] r[14], .sub r[21] r[11] r[14],
   .mul r[21] r[20] r[21], .mul r[20] r[12] r[14]]

@[expose] def bezoutCode : Text := bankText% ReduceBasis.Bezout.code

theorem bezoutCode_eq : bezoutCode = ReduceBasis.Bezout.code := rfl

theorem phi_size_le (p q : ℕ) : (phi p q).size ≤ p.size + q.size :=
  (Nat.size_le_size (Nat.mul_le_mul (Nat.sub_le p 1) (Nat.sub_le q 1))).trans
    (Implementation.addressBits_mul_le p q)

end RSA.Machine.Primitives
