import ExactCVP.ReleaseAtanLoopText

/-!
# Operand widths for the pass and its caller

The only series-dependent input is a common bound for the five mathematical
fields at every prefix, including the endpoints. In particular the odd field
bounds every remaining count, even if that count is larger than the RAM bank.
-/

namespace CVPRelease.AtanLoop

open LinftySVP.Algorithm LinftySVP.Layered.Main
open RSA.RAM.Lib.Compose
open Series

structure FieldBits (B : ℕ) (a : Atan) : Prop where
  num : bits a.num ≤ B
  den : bits a.den ≤ B
  power : bits a.power ≤ B
  odd : bits a.odd ≤ B
  sign : bits a.sign ≤ B

def PassBits (B : ℕ) (c : ℤ) (k : ℕ) : Prop :=
  ∀ i ≤ k, FieldBits B (atan c i)

theorem odd_eq (c : ℤ) (k : ℕ) : (atan c k).odd = 2 * (k : ℤ) + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (atan c k).odd + 2 = _
    omega

variable {B k : ℕ} {c : ℤ} {w : Window}

theorem PassBits.arg (h : PassBits B c k) : bits c ≤ B :=
  (h 0 (Nat.zero_le _)).power

/-- Includes the initial positive test, the decrement operands and the final zero test. -/
theorem PassBits.count (h : PassBits B c k) {i : ℕ} (hi : i ≤ k) : bits (i : ℤ) ≤ B := by
  have ho := (h k le_rfl).odd
  rw [odd_eq] at ho
  refine le_trans (Nat.size_le_size ?_) ho
  change i ≤ (2 * (k : ℤ) + 1).natAbs
  omega

theorem literal_word (room : ctl < w.hi) {n : ℕ} (small : n ≤ 256) :
    bits (n : ℤ) ≤ (w.env 0).width :=
  address_word (small.trans room.le)

theorem product_bits {x y : ℤ} {a b : ℕ} (hx : bits x ≤ a) (hy : bits y ≤ b) :
    bits (x * y) ≤ a + b :=
  (bits_mul_bound x y).trans (Nat.add_le_add hx hy)

/-- The four non-field products that can be read by later instructions.
The square is computed once at entry, even on the zero-term path. -/
structure StepWords (W : ℕ) (c : ℤ) (a : Atan) : Prop where
  square : bits (c * c) ≤ W
  factor : bits (a.odd * a.power) ≤ W
  signed : bits (a.sign * a.den) ≤ W
  scaled : bits (a.num * (a.odd * a.power)) ≤ W

theorem stepWords {a : Atan} {W : ℕ} (width : 3 * B ≤ W)
    (hc : bits c ≤ B) (h : FieldBits B a) : StepWords W c a := by
  have f := product_bits h.odd h.power
  exact ⟨(product_bits hc hc).trans (by omega), f.trans (by omega),
    (product_bits h.sign h.den).trans (by omega), (product_bits h.num f).trans (by omega)⟩

/-- Scaled numerators, both cross-products and both final words. -/
structure CombineWords (W : ℕ) (a b : Atan) : Prop where
  left : bits (16 * a.num) ≤ W
  right : bits (4 * b.num) ≤ W
  leftCross : bits (16 * a.num * b.den) ≤ W
  rightCross : bits (4 * b.num * a.den) ≤ W
  num : bits (16 * a.num * b.den - 4 * b.num * a.den) ≤ W
  den : bits (a.den * b.den) ≤ W

theorem combineWords {a b : Atan} {W : ℕ} (width : 3 * B ≤ W) (large : 6 ≤ B)
    (ha : FieldBits B a) (hb : FieldBits B b) : CombineWords W a b := by
  have l := product_bits (show bits (16 : ℤ) ≤ 5 from le_rfl) ha.num
  have r := product_bits (show bits (4 : ℤ) ≤ 3 from le_rfl) hb.num
  have x := product_bits l hb.den
  have y := product_bits r ha.den
  have z := bits_sub_bound _ _ (L := 5+B+B) x (y.trans (by omega))
  exact ⟨l.trans (by omega), r.trans (by omega), x.trans (by omega), y.trans (by omega),
    z.trans (by omega), (product_bits ha.den hb.den).trans (by omega)⟩

end CVPRelease.AtanLoop
