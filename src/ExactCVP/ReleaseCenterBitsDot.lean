import ExactCVP.ReleaseCenterBitsWindow

/-!
# One common denominator for an affine row

For the expression `a - ∑ j, x j * f j`, clear the offset and the coefficients
before multiplying by any integer input. The very same positive denominator
works for every history and every partial sum. The estimates below also
cover the unreduced integer operands of this evaluation.
-/

namespace CVPRelease.CenterBits

open CVPBase.Distance (clear clear_eq)
open ScalarBounds (ratBits size_mul size_add size_sub_int)

variable {n H U W : ℕ}

/-- The offset contributes one factor, even for an empty row. -/
def dotDen (a : ℚ) (f : Fin n → ℚ) : ℕ :=
  a.den * (List.ofFn fun j => (f j).den).foldr Nat.mul 1

/-- The unreduced numerator at the supplied common denominator. -/
def dotNum (D : ℕ) (a : ℚ) (f : Fin n → ℚ) (x : Fin n → ℤ) : ℤ :=
  clear D a - (List.ofFn fun j => x j * clear D (f j)).foldr Int.add 0

/-- Additional bits for a single affine evaluation with integer operands. -/
def dotGrowth (n H : ℕ) : ℕ := H + (n + 1) * H + n + 1

section Identity

variable (a : ℚ) (f : Fin n → ℚ) (x : Fin n → ℤ)

theorem dotDen_eq : dotDen a f = a.den * ∏ j, (f j).den :=
  congrArg (a.den * ·) List.prod_ofFn

theorem dotNum_eq (D : ℕ) :
    dotNum D a f x = clear D a - ∑ j, x j * clear D (f j) :=
  congrArg (clear D a - ·) List.sum_ofFn

theorem dotDen_pos : 0 < dotDen a f := by
  rw [dotDen_eq]
  exact Nat.mul_pos a.den_pos (Finset.prod_pos fun _ _ => Rat.den_pos _)

theorem offset_dvd : a.den ∣ dotDen a f := by
  rw [dotDen_eq]
  exact dvd_mul_right ..

theorem coefficient_dvd (j : Fin n) : (f j).den ∣ dotDen a f := by
  rw [dotDen_eq]
  exact (Finset.dvd_prod_of_mem (fun i => (f i).den) (Finset.mem_univ j)).trans (dvd_mul_left ..)

/-- Casting the integer accumulator recovers the exact scaled partial dot. -/
theorem partial_eq (s : Finset (Fin n)) :
    let D := dotDen a f
    ((∑ j ∈ s, x j * clear D (f j) : ℤ) : ℚ) =
      D * ∑ j ∈ s, (x j : ℚ) * f j := by
  intro D
  rw [Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Int.cast_mul, clear_eq _ (coefficient_dvd a f j), mul_left_comm]

/-- A single fraction for the full row, independent of any coprimality
between the input denominators. -/
theorem dot_eq :
    let D := dotDen a f
    a - (∑ j, (x j : ℚ) * f j) = (dotNum D a f x : ℚ) / D := by
  intro D
  have hD : (D : ℚ) ≠ 0 := by exact_mod_cast (dotDen_pos a f).ne'
  rw [eq_div_iff hD, dotNum_eq, Int.cast_sub, clear_eq _ (offset_dvd a f),
    partial_eq a f x Finset.univ, ← mul_sub, mul_comm]

theorem dot_den_dvd : (a - ∑ j, (x j : ℚ) * f j).den ∣ dotDen a f := by
  rw [dot_eq a f x, ← Int.cast_natCast, ← Rat.divInt_eq_div]
  exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)

end Identity

section Sizes

variable {a : ℚ} {f : Fin n → ℚ} {x : Fin n → ℤ}

/-- Every subproduct, including the empty product, is bounded without
using the size of any integer input. -/
theorem subprod_le (hf : ∀ j, Spine.Fits H (f j)) (s : Finset (Fin n)) :
    (∏ j ∈ s, (f j).den) ≤ 2 ^ (s.card * H) := by
  rw [Nat.mul_comm, pow_mul, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun j _ => (hf j).2.le)

theorem dotDen_size (ha : Spine.Fits H a) (hf : ∀ j, Spine.Fits H (f j)) :
    (dotDen a f).size ≤ (n + 1) * H := by
  have h := subprod_le hf Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [Nat.size_le, dotDen_eq, Nat.add_mul, one_mul, Nat.add_comm, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le ha.2 h (by positivity)

theorem clear_size {D : ℕ} (hD : D.size ≤ W) (ha : Spine.Fits H a) :
    (clear D a).natAbs.size ≤ H + W := by
  rw [clear, Int.natAbs_mul, Int.natAbs_natCast]
  exact size_mul ha.size.1 ((Nat.size_le_size (Nat.div_le_self ..)).trans hD)

/-- Each addition needs at most one carry bit. This works in every order
and also for a partial accumulator with no entries. -/
theorem sum_size {g : Fin n → ℤ} (hg : ∀ j, (g j).natAbs.size ≤ W)
    (s : Finset (Fin n)) : (∑ j ∈ s, g j).natAbs.size ≤ W + s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj, ← Nat.add_assoc]
    exact (Nat.size_le_size (Int.natAbs_add_le ..)).trans
      (size_add ((hg j).trans (Nat.le_add_right _ _)) ih)

/-- Magnitude widths before reduction. The integer input budget occurs
only once in the product, the accumulator and the final subtraction. -/
structure DotBounds (a : ℚ) (f : Fin n → ℚ) (x : Fin n → ℤ) (H U : ℕ) : Prop where
  denominator : (dotDen a f).size ≤ (n + 1) * H
  offset : (clear (dotDen a f) a).natAbs.size ≤ H + (n + 1) * H
  coefficient : ∀ j, (clear (dotDen a f) (f j)).natAbs.size ≤ H + (n + 1) * H
  term : ∀ j, (x j * clear (dotDen a f) (f j)).natAbs.size ≤ U + (H + (n + 1) * H)
  accumulator : ∀ s : Finset (Fin n),
    (∑ j ∈ s, x j * clear (dotDen a f) (f j)).natAbs.size ≤ U + (H + (n + 1) * H) + s.card
  numerator : (dotNum (dotDen a f) a f x).natAbs.size ≤ U + dotGrowth n H

theorem dot_bounds (ha : Spine.Fits H a) (hf : ∀ j, Spine.Fits H (f j))
    (hx : ∀ j, (x j).natAbs.size ≤ U) : DotBounds a f x H U := by
  have hd := dotDen_size ha hf
  have hc := clear_size hd ha
  have he (j : Fin n) := clear_size hd (hf j)
  have ht (j : Fin n) :
      (x j * clear (dotDen a f) (f j)).natAbs.size ≤ U + (H + (n + 1) * H) := by
    rw [Int.natAbs_mul]
    exact size_mul (hx j) (he j)
  have hs := sum_size (g := fun j => x j * clear (dotDen a f) (f j)) ht
  refine ⟨hd, hc, he, ht, hs, ?_⟩
  have hu := hs Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at hu
  rw [dotNum_eq, dotGrowth, ← Nat.add_assoc, ← Nat.add_assoc]
  exact size_sub_int (hc.trans (by omega)) hu

/-- If an intermediate sum is reduced, it fits the same budget as the
integer accumulator. The fraction still uses the original row product. -/
theorem DotBounds.partial_ratBits (h : DotBounds a f x H U) (s : Finset (Fin n)) :
    ratBits (∑ j ∈ s, (x j : ℚ) * f j) ≤ U + (H + (n + 1) * H) + s.card := by
  have hd : (dotDen a f : ℤ) ≠ 0 := by exact_mod_cast (dotDen_pos a f).ne'
  apply ScalarBounds.ratBits_fraction hd _ (h.accumulator s)
  · rw [Int.natAbs_natCast]
    exact h.denominator.trans (by omega)
  · rw [Int.cast_natCast, eq_div_iff (by exact_mod_cast (dotDen_pos a f).ne'),
      partial_eq a f x s, mul_comm]

/-- The canonical denominator still divides the same fixed product, and
reduction cannot increase the absolute numerator. -/
theorem DotBounds.ratBits_le (h : DotBounds a f x H U) :
    ratBits (a - ∑ j, (x j : ℚ) * f j) ≤ U + dotGrowth n H := by
  let D := dotDen a f
  have hd : (D : ℤ) ≠ 0 := by exact_mod_cast (dotDen_pos a f).ne'
  apply ScalarBounds.ratBits_fraction hd _ h.numerator
  · rw [Int.natAbs_natCast]
    exact h.denominator.trans (by unfold dotGrowth; omega)
  · rw [Int.cast_natCast]
    exact dot_eq a f x

end Sizes

#print axioms dotDen
#print axioms dotNum
#print axioms dotGrowth
#print axioms dot_eq
#print axioms dot_den_dvd
#print axioms dot_bounds
#print axioms DotBounds.partial_ratBits
#print axioms DotBounds.ratBits_le

end CVPRelease.CenterBits
