import ExactCVP.ReleaseMixedRadixDecode

/-!
# Integer realization and height of one center

A row denominator depends only on the rational table and the target. The
dot product is evaluated once with this denominator, also at intermediate
accumulators. No factor of the row length multiplies the suffix bit width.
-/

namespace CVPRelease.MixedRadix

open Spec CVPBase
open Spine (Fits)
open Tiny (Table center roundQ coordQ)
open CenterBits (dotDen dotNum DotBounds dotGrowth)
open ScalarBounds (ratBits)

variable {m n H W Y : ℕ} (A : Basis m n) (t : Fin m → ℚ) (g : Table m n)

def row (i j : Fin n) : ℚ := if i < j then coordQ g i (Tiny.col A j) else Tiny.zeroQ

/-- Field bounds may be given directly even for a nonstandard table. -/
structure Fields (H : ℕ) : Prop where
  target : ∀ i, Fits H (coordQ g i t)
  matrix : ∀ i j, Fits H (row A g i j)

/-- Projection, one dot product, and division by a squared length. -/
def fieldBits (m n W : ℕ) : ℕ :=
  let G := ProjectionBits.poly m n W
  LevelBits.dotBits m G W + G

theorem fields (ha : LinearIndependent ℚ A.col) (hb : ∀ r j, Fits W (A r j))
    (ht : ∀ r, Fits W (t r)) : Fields A t (Tiny.table A) (fieldBits m n W) := by
  obtain ⟨_,hg,hl⟩ := ProjectionBits.uniform ha hb ht
  have bound (i : Fin n) {u : Fin m → ℚ} (hu : ∀ r, Fits W (u r)) :
      Fits (fieldBits m n W) (coordQ (Tiny.table A) i u) := by
    rw [Tiny.coordQ_eq]
    exact LevelBits.coordinate_fits ha i (hg i) (hl i) hu
  refine ⟨fun i => bound i ht, fun i j => ?_⟩
  rw [row]
  split
  · exact bound i (u := Tiny.col A j) fun r => hb r j
  · have h : 1 ≤ fieldBits m n W := (ScalarBounds.ratBits_pos _).trans_le
      (CenterBits.fits_iff.mp (bound i ht))
    exact (show Fits 1 Tiny.zeroQ by unfold Fits; decide).mono h

theorem center_affine (i : Fin n) (z : Coeff n) :
    center A t g i z = coordQ g i t - ∑ j, (z j : ℚ) * row A g i j := by
  simp only [center, Tiny.subQ_eq, Tiny.sumQ_eq, Tiny.mulQ_eq, Tiny.integerQ_eq,
    Tiny.zeroQ_eq, row, mul_ite, mul_zero]

theorem center_congr (i : Fin n) {z y : Coeff n} (h : ∀ j, i < j → z j = y j) :
    center A t g i z = center A t g i y := by
  rw [center_affine, center_affine]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [row]
  split
  · next hij => rw [h j hij]
  · rw [Tiny.zeroQ_eq, mul_zero, mul_zero]

/-- Euclidean division rounds both signs toward the greater integer at a half tie. -/
def roundRatio (N : ℤ) (D : ℕ) : ℤ := (2*N + (D : ℤ)) / ((2*D : ℕ) : ℤ)

theorem roundRatio_eq (N : ℤ) {D : ℕ} (hd : 0 < D) :
    roundRatio N D = round ((N : ℚ) / D) := by
  rw [roundRatio, ← Rat.floor_intCast_div_natCast, round_eq]
  congr 1
  push_cast
  have hp : (D : ℚ) ≠ 0 := by positivity
  field_simp

def rounded (i : Fin n) (z : Coeff n) : ℤ :=
  let b := coordQ g i t
  let f := row A g i
  let D := dotDen b f
  roundRatio (dotNum D b f z) D

theorem rounded_eq (i : Fin n) (z : Coeff n) :
    rounded A t g i z = roundQ (center A t g i z) := by
  rw [rounded, roundRatio_eq _ (CenterBits.dotDen_pos ..), Tiny.roundQ_eq, center_affine,
    CenterBits.dot_eq]

/-- Height and intermediate arithmetic of a row, before and after reduction. -/
structure CenterHeight (i : Fin n) (z : Coeff n) (H Y : ℕ) : Prop where
  dot : DotBounds (coordQ g i t) (row A g i) z H Y
  reduced : ratBits (center A t g i z) ≤ Y + dotGrowth n H
  denominator : (center A t g i z).den.size ≤ (n+1)*H
  dividend :
    let b := coordQ g i t
    let f := row A g i
    let D := dotDen b f
    (2 * dotNum D b f z + (D : ℤ)).natAbs.size ≤ Y + dotGrowth n H + 2
  divisor : (2 * dotDen (coordQ g i t) (row A g i)).size ≤ (n+1)*H + 1

theorem twice_size {x b : ℕ} (h : x.size ≤ b) : (2*x).size ≤ b + 1 := by
  rw [two_mul]
  exact ScalarBounds.size_add h h

variable {A t g}

/-- Rational center height is charged separately from the magnitude induction. -/
theorem center_height (hf : Fields A t g H) (i : Fin n) {z : Coeff n}
    (hz : ∀ j, (z j).natAbs.size ≤ Y) : CenterHeight A t g i z H Y := by
  have h := CenterBits.dot_bounds (hf.target i) (hf.matrix i) hz
  refine ⟨h, ?_, ?_, ?_, twice_size h.denominator⟩
  · rw [center_affine]
    exact h.ratBits_le
  · rw [center_affine]
    exact (Nat.size_le_size (Nat.le_of_dvd (CenterBits.dotDen_pos ..)
      (CenterBits.dot_den_dvd ..))).trans h.denominator
  · intro b f D
    apply (Nat.size_le_size (Int.natAbs_add_le ..)).trans
    apply ScalarBounds.size_add
    · rw [Int.natAbs_mul]
      exact twice_size h.numerator
    · rw [Int.natAbs_natCast]
      exact h.denominator.trans (by unfold dotGrowth; omega)

/-- Even if the unwritten prefix contains arbitrary integers, its entries
cannot affect the center or the rational denominator. -/
theorem center_suffix_height (hf : Fields A t g H) (i : Fin n) {z : Coeff n}
    (hz : ∀ j, i < j → (z j).natAbs.size ≤ Y) :
    ratBits (center A t g i z) ≤ Y + dotGrowth n H ∧
      (center A t g i z).den.size ≤ (n+1)*H := by
  have h := center_height hf i (z := Reverse.before i z) (Y := Y) (by
    intro j
    rw [Reverse.before]
    split
    · next hij => exact hz j hij
    · simp)
  rw [center_congr A t g i (y := Reverse.before i z)
    (fun j hj => by rw [Reverse.before, ite_eq_left hj])]
  exact ⟨h.reduced, h.denominator⟩

#print axioms row
#print axioms fieldBits
#print axioms roundRatio
#print axioms rounded
#print axioms center_affine
#print axioms center_congr
#print axioms roundRatio_eq
#print axioms twice_size
#print axioms fields
#print axioms rounded_eq
#print axioms center_height
#print axioms center_suffix_height

end CVPRelease.MixedRadix
