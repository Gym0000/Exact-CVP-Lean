module
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic
public section
namespace GDD.External.Pi
/-- The absolute numerator and positive denominator of the reduced rational are at most `2^L`. -/
@[expose] def HeightLE (L : ℕ) (r : ℚ) : Prop :=
  r.num.natAbs ≤ 2 ^ L ∧ r.den ≤ 2 ^ L
/-- Reducing an input fraction with positive denominator preserves its height bound. -/
theorem heightLE_of_fraction {L : ℕ} {a : ℤ} {b : ℕ} (hb : 0 < b)
    (haL : a.natAbs ≤ 2 ^ L) (hbL : b ≤ 2 ^ L) : HeightLE L ((a : ℚ) / (b : ℚ)) := by
  have hbz : (b : ℤ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [← Int.cast_natCast (R := ℚ), Rat.intCast_div_eq_divInt]
  have hd := Int.natCast_dvd_natCast.mp (Rat.den_dvd a b)
  refine ⟨?_, (Nat.le_of_dvd hb hd).trans hbL⟩
  obtain rfl | ha0 := eq_or_ne a 0
  · simp
  · have hn := Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd a hbz)
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr ha0) hn).trans haL

end GDD.External.Pi
