import ExactCVP.ReleaseMixedRadixRate

/-!
# Preparing the affine rows from the shared Gram–Schmidt table

For every coordinate, including those of the target, bound both dot
products on arbitrary subsets of ambient rows. A separate elementary
bound covers cross-products and sums before fraction reduction.
-/

namespace CVPRelease.MixedRadix

open Spec CVPBase
open Spine (Fits)
open Tiny (Table coordQ)
open scoped Matrix

variable {m n W G : ℕ} {A : Basis m n} {t : Fin m → ℚ}

theorem width_le_poly (m n W : ℕ) : W ≤ ProjectionBits.poly m n W := by
  unfold ProjectionBits.poly ProjectionBits.detBits ProjectionBits.inputBits
  dsimp only
  have h := Nat.le_mul_of_pos_left (m + ((m*(W+n*W)+W) + (m*(W+n*W)+W)))
    (show 0 < n+1 from Nat.succ_pos n)
  omega

def pairBits (m n W : ℕ) :=
  let g := ProjectionBits.poly m n W
  LevelBits.dotBits m g g

theorem partial_dot {u v : Fin m → ℚ} (hu : ∀ i, Fits G (u i)) (hv : ∀ i, Fits G (v i))
    (s : Finset (Fin m)) :
    Fits (LevelBits.dotBits m G G) (∑ r ∈ s, u r * v r) := by
  let x := fun i => if i ∈ s then u i else Tiny.zeroQ
  have hx (i) : Fits G (x i) := by
    unfold x
    split
    · exact hu i
    · exact (show Fits 1 Tiny.zeroQ by unfold Fits; decide).mono
        ((ScalarBounds.ratBits_pos _).trans_le (CenterBits.fits_iff.mp (hu i)))
  have h := LevelBits.dot_fits hx hv
  simpa only [dotProduct, x, ite_mul, Tiny.zeroQ_eq, zero_mul, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter] using h

/-- Integer operands in the rational product, division, addition and subtraction.
For division the denominator may be signed before normalization. -/
structure CrossBounds (x y : ℚ) (W : ℕ) : Prop where
  numerator : (x.num * y.num).natAbs.size ≤ 2*W
  denominator : (x.den * y.den).size ≤ 2*W
  lhs : (x.num * (y.den : ℤ)).natAbs.size ≤ 2*W
  rhs : (y.num * (x.den : ℤ)).natAbs.size ≤ 2*W
  add : (x.num * (y.den : ℤ) + y.num * (x.den : ℤ)).natAbs.size ≤ 2*W+1
  sub : (x.num * (y.den : ℤ) - y.num * (x.den : ℤ)).natAbs.size ≤ 2*W+1

theorem cross_bounds {x y : ℚ} (hx : Fits W x) (hy : Fits W y) : CrossBounds x y W := by
  have aux {a b : ℚ} (ha : Fits W a) (hb : Fits W b) :
      (a.num * (b.den : ℤ)).natAbs.size ≤ 2*W := by
    rw [two_mul,Int.natAbs_mul,Int.natAbs_natCast]
    exact ScalarBounds.size_mul ha.size.1 hb.size.2
  have l := aux hx hy
  have r := aux hy hx
  refine ⟨?_,?_,l,r,?_,ScalarBounds.size_sub_int l r⟩
  · rw [two_mul,Int.natAbs_mul]
    exact ScalarBounds.size_mul hx.size.1 hy.size.1
  · rw [two_mul]
    exact ScalarBounds.size_mul hx.size.2 hy.size.2
  · exact (Nat.size_le_size (Int.natAbs_add_le ..)).trans (ScalarBounds.size_add l r)

/-- Dot-product operands and partial accumulators all fit one width.
In particular the division has a nonzero divisor on the shared table. -/
structure CoordinateBounds (g : Table m n) (i : Fin n) (v : Fin m → ℚ) (W : ℕ) : Prop where
  gs : ∀ r, Fits (ProjectionBits.poly m n W) (g i r)
  argument : ∀ r, Fits W (v r)
  dot : ∀ s : Finset (Fin m), Fits (pairBits m n W) (∑ r ∈ s, g i r * v r)
  square : ∀ s : Finset (Fin m), Fits (pairBits m n W) (∑ r ∈ s, g i r * g i r)
  positive : 0 < Tiny.dotQ (g i) (g i)
  division : CrossBounds (Tiny.dotQ (g i) v) (Tiny.dotQ (g i) (g i)) (pairBits m n W)
  result : Fits (fieldBits m n W) (coordQ g i v)

theorem coordinate_bounds (ha : LinearIndependent ℚ A.col)
    (hb : ∀ r j, Fits W (A r j)) {v : Fin m → ℚ} (hv : ∀ r, Fits W (v r)) (i : Fin n) :
    CoordinateBounds (Tiny.table A) i v W := by
  obtain ⟨_,hg,hl⟩ := ProjectionBits.uniform ha hb hv
  have hd := partial_dot (hg i) (fun r => (hv r).mono (width_le_poly m n W))
  have hs := partial_dot (hg i) (hg i)
  have hq : Fits (fieldBits m n W) (coordQ (Tiny.table A) i v) := by
    rw [Tiny.coordQ_eq]
    exact LevelBits.coordinate_fits ha i (hg i) (hl i) hv
  refine ⟨?_,hv,?_,?_,?_,?_,hq⟩
  · rw [Tiny.table_eq]; exact hg i
  · rw [Tiny.table_eq]; exact hd
  · rw [Tiny.table_eq]; exact hs
  · rw [Tiny.table_eq,Tiny.dotQ_eq]
    exact (linearIndependent_iff_gsLengthSq_pos A).mp ha i
  · rw [Tiny.table_eq,Tiny.dotQ_eq,Tiny.dotQ_eq]
    exact cross_bounds (hd Finset.univ) (hs Finset.univ)

/-- Two successive partial sums suffice to bound the raw cross products
of each rational addition. Singleton subsets give the individual terms. -/
theorem partial_cross {u v : Fin m → ℚ} (hu : ∀ i, Fits G (u i)) (hv : ∀ i, Fits G (v i))
    (s : Finset (Fin m)) (i : Fin m) :
    CrossBounds (u i * v i) (∑ r ∈ s, u r * v r) (LevelBits.dotBits m G G) := by
  have h := partial_dot hu hv {i}
  rw [Finset.sum_singleton] at h
  exact cross_bounds h (partial_dot hu hv s)

#print axioms pairBits
#print axioms width_le_poly
#print axioms cross_bounds
#print axioms partial_dot
#print axioms coordinate_bounds
#print axioms partial_cross

end CVPRelease.MixedRadix
