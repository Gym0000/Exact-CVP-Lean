module

public import LinftySVP.Algorithm.Specification
public import LinftySVP.Random.BoundedUniform
@[expose] public section


/-!
# Representation bounds in the fixed sparse RAM

These bounds use the public machine's `bits`, `addressBits`, `space` and
`instructionCost` exactly. They apply to every memory satisfying the displayed
representation invariant, independently of any geometric good event or scale.
The invariants must still be established for the assembled algorithm; no
global polynomial bound or rational-arithmetic compiler is postulated here.
-/

namespace LinftySVP.Implementation

open Algorithm

theorem addressBits_mul_le (a b : ℕ) :
    addressBits (a * b) ≤ addressBits a + addressBits b := by
  have h := Random.bits_mul_le (a : ℤ) (b : ℤ)
  change Nat.size (a * b) ≤ Nat.size a + Nat.size b
  simpa only [bits, FasterSVP.RAM.bits, Int.natAbs_mul, Int.natAbs_natCast] using h

theorem addressBits_pow_le (a k : ℕ) : addressBits (a ^ k) ≤ k * addressBits a + 1 := by
  induction k with
  | zero => simp [addressBits, FasterSVP.RAM.bitsN]
  | succ k ih =>
      rw [pow_succ]
      have h := addressBits_mul_le (a ^ k) a
      simp only [Nat.succ_mul]
      omega

/-- Integer division never increases the dividend's bit length, even under
the machine's total division-by-zero semantics. -/
theorem bits_ediv_le (x y : ℤ) : bits (x / y) ≤ bits x :=
  Nat.size_le_size (Int.natAbs_ediv_le_natAbs x y)

/-! ## HNF reduction and offset sizes on every arithmetic path -/

open FasterSVP.GDD26

end LinftySVP.Implementation
