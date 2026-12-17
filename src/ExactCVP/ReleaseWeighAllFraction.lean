import ExactCVP.ReleaseWeighAllCoin

/-!
# Arbitrary positive denominators

The value of a physical pair is used only in specifications. Its width is
measured on the original words, including any common factor.
-/

namespace CVPRelease.WeighAll

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits ratBits_le)
open IntegerTable (build rowText rowWrites RowInputs coinWidth)
open Suffix (minimum lookup)

/-- A signed numerator with a strictly positive, possibly unreduced denominator. -/
structure Fraction where
  num : ℤ
  den : ℕ
  pos : 0 < den

def Fraction.value (x : Fraction) : ℚ := Rat.divInt x.num (Int.ofNat x.den)

theorem Fraction.eq (x : Fraction) : x.value = (x.num : ℚ) / x.den := by
  simp [Fraction.value, Rat.divInt_eq_div]

def Fraction.ofRat (x : ℚ) : Fraction := ⟨x.num, x.den, x.den_pos⟩

@[simp] theorem Fraction.value_ofRat (x : ℚ) : (Fraction.ofRat x).value = x :=
  (Fraction.eq _).trans (Rat.num_div_den x)

def fieldBits (x : Fraction) : ℕ := max (ScalarBounds.bits x.num.natAbs) (ScalarBounds.bits x.den)

theorem fieldBits_le {x : Fraction} {w : ℕ} :
    fieldBits x ≤ w ↔ bits x.num ≤ w ∧ addressBits x.den ≤ w := by
  simp only [fieldBits, ScalarBounds.bits_eq_size, max_le_iff]
  rfl

@[simp] theorem fieldBits_ofRat (x : ℚ) : fieldBits (Fraction.ofRat x) = ratBits x := rfl

def values {N : ℕ} (v : Fin N → Fraction) (i : Fin N) : ℚ := (v i).value

def cross (u lo : Fraction) : ℤ := u.num * lo.den - lo.num * u.den

def rowNum (u lo Q : Fraction) : ℤ := cross u lo * Q.den

def rowDen (u lo Q : Fraction) : ℤ := (u.den : ℤ) * lo.den * Q.num

variable {u lo Q : Fraction} {w t : ℕ}

theorem cross_nonneg (u lo : Fraction) : 0 ≤ cross u lo ↔ lo.value ≤ u.value := by
  have hu : 0 < (u.den : ℚ) := by exact_mod_cast u.pos
  have hl : 0 < (lo.den : ℚ) := by exact_mod_cast lo.pos
  rw [Fraction.eq, Fraction.eq, div_le_div_iff₀ hl hu, cross, sub_nonneg]
  norm_cast

theorem cross_width (hu : fieldBits u ≤ w) (hl : fieldBits lo ≤ w) :
    bits (u.num * (lo.den : ℤ)) ≤ 2*w ∧ bits (lo.num * (u.den : ℤ)) ≤ 2*w ∧
      bits (cross u lo) ≤ 2*w+1 := by
  obtain ⟨un, ud⟩ := fieldBits_le.mp hu
  obtain ⟨mn, md⟩ := fieldBits_le.mp hl
  rw [two_mul]
  have x := AtanLoop.product_bits (y := (lo.den : ℤ)) un md
  have y := AtanLoop.product_bits (y := (u.den : ℤ)) mn ud
  exact ⟨x, y, bits_sub_bound _ _ x y⟩

theorem row_bounds (hu : fieldBits u ≤ w) (hl : fieldBits lo ≤ w) (ht : fieldBits Q ≤ t) :
    bits (rowNum u lo Q) ≤ coinWidth w t ∧ bits (rowDen u lo Q) ≤ coinWidth w t := by
  have d := AtanLoop.product_bits (x := (u.den : ℤ)) (y := (lo.den : ℤ))
    (fieldBits_le.mp hu).2 (fieldBits_le.mp hl).2
  unfold coinWidth
  exact ⟨(AtanLoop.product_bits (y := (Q.den : ℤ)) (cross_width hu hl).2.2
    (fieldBits_le.mp ht).2).trans (by omega),
    (AtanLoop.product_bits d (fieldBits_le.mp ht).1).trans (by omega)⟩

theorem rowDen_pos (u lo : Fraction) (hQ : 0 < Q.value) : 0 < rowDen u lo Q := by
  have hd : 0 < (Q.den : ℚ) := by exact_mod_cast Q.pos
  rw [Fraction.eq, lt_div_iff₀ hd, zero_mul] at hQ
  exact mul_pos (mul_pos (by exact_mod_cast u.pos) (by exact_mod_cast lo.pos))
    (by exact_mod_cast hQ)

theorem fraction_eq (u lo Q : Fraction) :
    (u.value - lo.value) / Q.value = (rowNum u lo Q : ℚ) / rowDen u lo Q := by
  have hu : (u.den : ℚ) ≠ 0 := by exact_mod_cast u.pos.ne'
  have hl : (lo.den : ℚ) ≠ 0 := by exact_mod_cast lo.pos.ne'
  simp only [Fraction.eq, rowNum, cross, rowDen]
  push_cast
  rw [← div_div_div_eq, mul_comm (lo.num : ℚ) (u.den : ℚ), ← div_sub_div _ _ hu hl]

theorem row_coin (b : ℕ) (hQ : 0 < Q.value) (le : lo.value ≤ u.value) :
    Series.coin b (rowNum u lo Q) (rowDen u lo Q) =
      Series.coin b (IntegerTable.exponentNum u.value lo.value Q.value)
        (IntegerTable.exponentDen u.value lo.value Q.value) := by
  apply coin_eq b (mul_nonneg ((cross_nonneg u lo).mpr le) (Int.natCast_nonneg _))
    (rowDen_pos u lo hQ) (IntegerTable.exponentNum_nonneg le _)
    (IntegerTable.exponentDen_pos _ _ hQ)
  exact (fraction_eq u lo Q).symm.trans (IntegerTable.exponent_eq ..)

#print axioms Fraction.ofRat
#print axioms fieldBits
#print axioms row_coin

end CVPRelease.WeighAll
