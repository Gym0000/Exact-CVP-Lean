import ExactCVP.ReleasePick
import ExactCVP.ReleaseVarianceRAM
import ExactCVP.ReleaseLevelReuse

/-!
# The integer test for each consecutive pivot

The logical fractions are related to the two physical words without
any coprimality condition. All the arithmetic used by the test is signed.
-/

namespace CVPRelease.PickScan

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)


structure Fraction where
  num : ℤ
  den : ℤ

structure Represents (p : Fraction) (x : ℚ) : Prop where
  num : 0 ≤ p.num
  den : 0 < p.den
  exactValue : (p.num : ℚ) / p.den = x

theorem Represents.nonneg {p : Fraction} {x : ℚ} (h : Represents p x) : 0 ≤ x := by
  rw [← h.exactValue]
  exact div_nonneg (by exact_mod_cast h.num) (by exact_mod_cast h.den.le)

/-- The precomputed right-hand factor shared by all iterations. -/
def factor (b : ℕ) (p : Fraction) : ℤ :=
  ((b : ℤ) + b) * (b + (b : ℤ)) * p.num

/-- The only failing branch is a strictly positive difference. -/
def difference (b : ℕ) (p v : Fraction) := v.num * p.den - factor b p * v.den

variable {m n i b : ℕ} {xs : Fin m → ℚ} {x s : ℚ} {p v : Fraction}
  {a : Fin m → Fraction}

theorem cross_iff (hx : Represents v x) (hs : Represents p s) :
    difference b p v ≤ 0 ↔ x ≤ ((b : ℚ) + b)^2 * s := by
  rw [difference, sub_nonpos, ← hx.exactValue, ← hs.exactValue, ← mul_div_assoc,
    div_le_div_iff₀ (Int.cast_pos.mpr hx.den) (Int.cast_pos.mpr hs.den), pow_two, factor]
  exact_mod_cast Iff.rfl

/-- Every earlier position passes, and the proper cut itself fails. -/
theorem scan_spec (hx : ∀ j, Represents (a j) (xs j)) (hs : Represents p s) (b : ℕ) :
    let c := (Pick.scan xs b s).val
    c ≤ m ∧ (∀ j : Fin m, j.val < c → difference b p (a j) ≤ 0) ∧
      ∀ h : c < m, 0 < difference b p (a ⟨c, h⟩) := by
  rw [Pick.scan_eq_shortPrefix xs b s (fun j => (hx j).nonneg) hs.nonneg,
    ShortRank.shortPrefix]
  exact ⟨Nat.le_of_lt_succ (Fin.isLt _),
    fun j hj => (cross_iff (hx j) hs).mpr (ShortRank.squaredPrefix_pass _ _ hj),
    fun h => lt_of_not_ge fun le =>
      ShortRank.squaredPrefix_fail _ _ h ((cross_iff (hx _) hs).mp le)⟩

/-- This power is supplied by the enclosing search, including at index zero. -/
def power (n i : ℕ) := Nat.pow (Pick.N n) (24*i)

def fourth (n : ℕ) : ℤ :=
  let z := (Pick.N n : ℤ)
  (z*z)*(z*z)

def lower (p : Fraction) (n i : ℕ) : Fraction :=
  ⟨p.num * power n i, p.den * (fourth n * fourth n)⟩

def upper (p : Fraction) (n i : ℕ) : Fraction :=
  ⟨p.num * power n i * fourth n, p.den⟩

theorem fourth_eq (n : ℕ) : fourth n = ((Nat.pow (Pick.N n) 4 : ℕ) : ℤ) := by
  change _ = ((Pick.N n ^ 4 : ℕ) : ℤ)
  rw [Nat.cast_pow, show 4 = 2 + 2 from rfl, pow_add, pow_two]
  rfl

theorem eighth_eq (n : ℕ) :
    fourth n * fourth n = ((Nat.pow (Pick.N n) 8 : ℕ) : ℤ) := by
  change _ = ((Pick.N n ^ 8 : ℕ) : ℤ)
  rw [show 8 = 4 + 4 from rfl, pow_add, Nat.cast_mul, fourth_eq]
  rfl

theorem Represents.lower (h : Represents p s) (n i : ℕ) :
    Represents (PickScan.lower p n i) (Pick.rSq s n i) := by
  have hp : 0 < Nat.pow (Pick.N n) 8 := pow_pos (Pick.N_pos _) _
  unfold PickScan.lower Pick.rSq
  rw [eighth_eq, Pick.rescale_eq h.nonneg _ _ hp]
  refine ⟨mul_nonneg h.num (Int.natCast_nonneg _),
    mul_pos h.den (Int.natCast_pos.mpr hp), ?_⟩
  dsimp only
  rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
    ← div_div, mul_div_right_comm, h.exactValue]
  rfl

theorem Represents.upper (h : Represents p s) (n i : ℕ) :
    Represents (PickScan.upper p n i) (Pick.wSq s n i) := by
  unfold PickScan.upper Pick.wSq
  rw [fourth_eq, Pick.rescale_eq h.nonneg _ _ (by decide)]
  refine ⟨mul_nonneg (mul_nonneg h.num (Int.natCast_nonneg _)) (Int.natCast_nonneg _),
    h.den, ?_⟩
  dsimp only
  rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
    mul_assoc, mul_div_right_comm, h.exactValue, Nat.cast_mul, Nat.cast_one, div_one]
  rfl

#print axioms difference
#print axioms power
#print axioms lower
#print axioms upper
#print axioms scan_spec
#print axioms Represents.lower
#print axioms Represents.upper

end CVPRelease.PickScan
