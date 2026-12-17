module

public import LinftySVP.Algorithm.StructuredSpec
public import LinftySVP.Algorithm.StructuredMemory
public import LinftySVP.Implementation.RepresentationBounds
public import LinftySVP.Algorithm.StructuredEffects
public import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibArithmeticGCD
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Int.Basic

@[expose] public section


/-!
# Paid normalization of a positive-denominator fraction

Inputs 10/11 are retained; 12/13 receive canonical num/den. The ordinary
Euclidean RAM loop uses the already proved `gcdIterations_le_size` only as
termination metadata. Neither gcd nor the rational decoder is an instruction.
The fixed source does not depend on the values or proof bounds.
-/

noncomputable section
namespace LinftySVP.Implementation.FractionNormalize
open Algorithm Algorithm.Structured
open FasterSVP.GDD26.Lib.Binary (gcdIterations gcdIterations_step gcdIterations_le_size)

theorem canonical_fields (p d : ℤ) (hd : 0 < d) :
    ((p : ℚ) / (d : ℚ)).num = p / (Int.gcd p d : ℤ) ∧
      (((p : ℚ) / (d : ℚ)).den : ℤ) = d / (Int.gcd p d : ℤ) := by
  rw [← Rat.divInt_eq_div]
  constructor
  · rw [Rat.num_divInt, Int.sign_eq_one_of_pos hd, one_mul, Int.gcd_comm]
  · rw [Rat.den_divInt, ite_eq_right (ne_of_gt hd), Int.natCast_ediv,
      Int.natAbs_of_nonneg (le_of_lt hd), Int.gcd_comm]

theorem canonical_width (p d : ℤ) (hd : 0 < d) (B : ℕ)
    (hp : bits p ≤ B) (hdb : bits d ≤ B) :
    bits ((p : ℚ) / d).num ≤ B ∧ bits (((p : ℚ) / d).den : ℤ) ≤ B := by
  rw [(canonical_fields p d hd).1, (canonical_fields p d hd).2]
  exact ⟨(bits_ediv_le _ _).trans hp, (bits_ediv_le _ _).trans hdb⟩

end LinftySVP.Implementation.FractionNormalize
