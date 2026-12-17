module

public import LinftySVP.Preprocessing.SizeReduction
public import LinftySVP.Algorithm.Model

@[expose] public section


/-!
# Exact integer arithmetic for the RAM rounding block

The identity below fixes the same tie convention as Mathlib `round`: ties go
towards positive infinity. Bit bounds use the public log-cost RAM's actual
integer bit-length function, not the magnitude of an uncharged real value.
-/

namespace LinftySVP.Preprocessing

open FasterSVP.GDD26

def integerRound (p : ℤ) (d : ℕ) : ℤ := (2 * p + d) / (2 * (d : ℤ))

theorem integerRound_eq_round (p : ℤ) (d : ℕ) (hd : 0 < d) :
    integerRound p d = round ((p : ℚ) / d) := by
  have heq : (p : ℚ) / d + 1 / 2 = ((2 * p + d : ℤ) : ℚ) / (2 * d : ℕ) := by
    push_cast
    field_simp
  rw [round_eq, heq, Rat.floor_intCast_div_natCast]
  simp [integerRound]

theorem ram_bits_add_le (p q : ℤ) :
    Algorithm.bits (p + q) ≤ Algorithm.bits p + Algorithm.bits q + 1 := by
  change (p + q).natAbs.size ≤ p.natAbs.size + q.natAbs.size + 1
  apply Nat.size_le.mpr
  have hp := Nat.lt_size_self p.natAbs
  have hq := Nat.lt_size_self q.natAbs
  have hpn : p.natAbs < 2 ^ (p.natAbs.size + q.natAbs.size) :=
    hp.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have hqn : q.natAbs < 2 ^ (p.natAbs.size + q.natAbs.size) :=
    hq.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  rw [pow_succ]
  omega

theorem ram_bits_ediv_le (p q : ℤ) : Algorithm.bits (p / q) ≤ Algorithm.bits p :=
  Nat.size_le_size (Int.natAbs_ediv_le_natAbs p q)

theorem rounding_intermediate_bits {p : ℤ} {d B : ℕ}
    (hp : Algorithm.bits p ≤ B) (hd : Algorithm.bits (d : ℤ) ≤ B) :
    Algorithm.bits (2 * p) ≤ 2 * B + 1 ∧
      Algorithm.bits (2 * p + d) ≤ 3 * B + 2 ∧
      Algorithm.bits (2 * (d : ℤ)) ≤ 2 * B + 1 ∧
      Algorithm.bits (integerRound p d) ≤ 3 * B + 2 := by
  have hp2 : Algorithm.bits (2 * p) ≤ 2 * B + 1 := by
    have h := ram_bits_add_le p p
    rw [← two_mul] at h
    omega
  have hn : Algorithm.bits (2 * p + d) ≤ 3 * B + 2 := by
    have h := ram_bits_add_le (2 * p) d
    omega
  have hd2 : Algorithm.bits (2 * (d : ℤ)) ≤ 2 * B + 1 := by
    have h := ram_bits_add_le (d : ℤ) d
    rw [← two_mul] at h
    omega
  exact ⟨hp2, hn, hd2, (ram_bits_ediv_le _ _).trans hn⟩

end LinftySVP.Preprocessing
