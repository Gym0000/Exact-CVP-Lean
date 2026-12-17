module

public import LinftySVP.Implementation.MatrixParsing

@[expose] public section


/-!
# Input-bit polynomial resources of the runtime rational-entry parser

The bounds below eliminate the finite scalar suprema in the actual procedure.
Only encoded input length and physical address bit lengths remain. No rational
values are enumerated, and no execution-width or cost assumption is supplied.
-/

noncomputable section

namespace LinftySVP.Implementation.MatrixParsing

open Algorithm Algorithm.Structured
open PacketParsing
open FasterSVP.GDD26 (encNat encInt encRat encVec encMat)

theorem addressBits_add_le (a b : ℕ) :
    addressBits (a + b) ≤ addressBits a + addressBits b + 1 := by
  have ha : bits (a : ℤ) ≤ addressBits a + addressBits b := by
    change addressBits a ≤ _; omega
  have hb : bits (b : ℤ) ≤ addressBits a + addressBits b := by
    change addressBits b ≤ _; omega
  change bits ((a + b : ℕ) : ℤ) ≤ _
  rw [Nat.cast_add]
  exact Random.bits_add_le (a : ℤ) (b : ℤ) ha hb

theorem addressBits_le_value (a : ℕ) : addressBits a ≤ a :=
  Nat.size_le.mpr Nat.lt_two_pow_self

/-! ## Full matrix headers, the same entry scan, and the same actual run -/

end LinftySVP.Implementation.MatrixParsing
