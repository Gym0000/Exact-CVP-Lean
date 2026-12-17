import ExactCVP.ReleaseSeries
import Mathlib

/-!
# Signed widths along the unreduced integer loops

The power gains at most 18 bits per iteration, and the odd counter gains at
most two. Thus the product used to update the fraction costs at most
`20 * i + 11` bits at iteration `i`. A quadratic bound absorbs this increase
and the carry in the numerator addition.
-/

namespace CVPRelease.AtanProof

open Series

/-- Binary magnitude length with one extra sign bit, including at zero.
The nonzero case computes the magnitude length using `Nat.log2`. -/
def signedBits (z : ℤ) : ℕ := if z.natAbs = 0 then 1 else z.natAbs.log2 + 2

/-- Compatibility with the magnitude width used in register bounds. -/
theorem signedBits_eq (z : ℤ) : signedBits z = z.natAbs.size + 1 := by
  by_cases h : z.natAbs = 0
  · simp [signedBits, h]
  rw [signedBits, ite_eq_right h]
  have hl : z.natAbs.log2 < z.natAbs.size := Nat.lt_size.mpr (Nat.log2_self_le h)
  have hu : z.natAbs.size ≤ z.natAbs.log2 + 1 := Nat.size_le.mpr Nat.lt_log2_self
  omega

@[simp] theorem signedBits_neg (z : ℤ) : signedBits (-z) = signedBits z := by
  simp [signedBits]

theorem signedBits_mul_le {x y : ℤ} {u v : ℕ}
    (hx : signedBits x ≤ u) (hy : signedBits y ≤ v) :
    signedBits (x * y) ≤ u + v := by
  have h : (x * y).natAbs.size ≤ x.natAbs.size + y.natAbs.size := by
    apply Nat.size_le.mpr
    rw [Int.natAbs_mul, pow_add]
    exact (Nat.mul_le_mul_right _ (Nat.lt_size_self _).le).trans_lt
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self _) (by positivity))
  simp only [signedBits_eq] at hx hy ⊢
  omega

theorem signedBits_add_le {x y : ℤ} {u v : ℕ}
    (hx : signedBits x ≤ u) (hy : signedBits y ≤ v) :
    signedBits (x + y) ≤ max u v + 1 := by
  let b := max x.natAbs.size y.natAbs.size
  have hx' : x.natAbs < 2 ^ b := Nat.size_le.mp (le_max_left _ _)
  have hy' : y.natAbs < 2 ^ b := Nat.size_le.mp (le_max_right _ _)
  have h : (x + y).natAbs.size ≤ b + 1 := by
    apply Nat.size_le.mpr
    rw [pow_succ, mul_two]
    exact (Int.natAbs_add_le _ _).trans_lt (Nat.add_lt_add hx' hy')
  simp only [signedBits_eq] at hx hy ⊢
  dsimp [b] at h
  omega

theorem signedBits_sub_le {x y : ℤ} {u v : ℕ}
    (hx : signedBits x ≤ u) (hy : signedBits y ≤ v) :
    signedBits (x - y) ≤ max u v + 1 := by
  rw [sub_eq_add_neg]
  exact signedBits_add_le hx (by rwa [signedBits_neg])

theorem signedBits_base {c : ℤ} (hc : 1 ≤ c) (hc' : c ≤ 239) : signedBits c ≤ 9 := by
  have h : c.natAbs ≤ 239 := by omega
  rw [signedBits_eq]
  exact Nat.succ_le_succ (Nat.size_le.mpr (h.trans_lt (by decide : 239 < 2 ^ 8)))

/-- Individual bounds on the five integer fields after `i` terms. -/
structure AtanGrowth (a : Atan) (i : ℕ) : Prop where
  num : signedBits a.num ≤ 16 * (i + 1) ^ 2
  den : signedBits a.den ≤ 16 * (i + 1) ^ 2
  power : signedBits a.power ≤ 18 * i + 9
  odd : signedBits a.odd ≤ 2 * i + 2
  sign : signedBits a.sign ≤ 2

variable {a : Atan} {i : ℕ} {c : ℤ}

theorem AtanGrowth.factor (h : AtanGrowth a i) :
    signedBits (a.odd * a.power) ≤ 20 * i + 11 :=
  (signedBits_mul_le h.odd h.power).trans (by omega)

private theorem next_room (i : ℕ) :
    16 * (i + 1) ^ 2 + (20 * i + 11) + 1 ≤ 16 * (i + 1 + 1) ^ 2 := by
  nlinarith

/-- A single step preserves the bounds even when the numerator changes sign. -/
theorem AtanGrowth.step (h : AtanGrowth a i) (hc : signedBits c ≤ 9) :
    AtanGrowth (a.step c) (i + 1) := by
  have room := next_room i
  constructor
  · exact (signedBits_add_le (signedBits_mul_le h.num h.factor)
      (signedBits_mul_le h.sign h.den)).trans (by omega)
  · exact (signedBits_mul_le h.den h.factor).trans (by omega)
  · exact (signedBits_mul_le h.power (signedBits_mul_le hc hc)).trans (by omega)
  · exact (signedBits_add_le h.odd (by decide : signedBits 2 ≤ 3)).trans (by omega)
  · change signedBits (-a.sign) ≤ 2
    rw [signedBits_neg]
    exact h.sign

/-- Growth depends only on input width. No positivity is needed for this induction. -/
theorem atan_growth (hc : signedBits c ≤ 9) (i : ℕ) : AtanGrowth (atan c i) i := by
  induction i with
  | zero =>
    exact ⟨(by decide : signedBits 0 ≤ 16), (by decide : signedBits 1 ≤ 16), hc,
      (by decide : signedBits 1 ≤ 2), (by decide : signedBits 1 ≤ 2)⟩
  | succ i ih => exact ih.step hc

end CVPRelease.AtanProof
