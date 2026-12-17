import ExactCVP.ReleaseMixedRadixPath
import ExactCVP.ReleaseMixedRadixTransport

/-!
# Bounds for integer scoring and transport

All accumulator estimates include every subset of indices. This covers
both directions of iteration. The score pays for a common scale once
and grows only logarithmically with the number of summands thereafter.
-/

namespace CVPRelease.MixedRadix

open Spec CVPBase.Distance
open Spine (Fits)
open ScalarBounds (bits)
open Tiny (Change push)

variable {m n Y W J : ℕ} {A : Basis m n} {t : Fin m → ℚ} {z : Coeff n} {U : Change n}

def scaleBits (m n W : ℕ) : ℕ := m * (W + n*W) + 1

def rowBits (m n W Y : ℕ) : ℕ := bits n + (W + scaleBits m n W + Y) + 1

def scoreBits (m n W Y : ℕ) : ℕ := bits m + 2 * rowBits m n W Y

def pushBits (n J Y : ℕ) : ℕ := bits n + (J + Y)

theorem partial_size {f : Fin n → ℤ} (h : ∀ j, (f j).natAbs.size ≤ W)
    (s : Finset (Fin n)) : (∑ j ∈ s, f j).natAbs.size ≤ bits n + W := by
  rw [ScalarBounds.bits_eq_size]
  have he : ∑ j ∈ s, f j = ∑ j, if j ∈ s then f j else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [he]
  apply CVPBase.Distance.sum_size
  intro j
  split
  · exact h j
  · simp

theorem scale_size (ha : ∀ i j, Fits W (A i j)) (ht : ∀ i, Fits W (t i)) :
    (scale A t).size ≤ scaleBits m n W := by
  rw [scale_eq]
  exact (Nat.size_le_size (ProjectionBits.denominator_bound ha ht)).trans_eq Nat.size_pow

/-- The intermediate products in forming the common scale also fit. -/
theorem subscale_size (ha : ∀ i j, Fits W (A i j)) (ht : ∀ i, Fits W (t i))
    {d : ℕ} (hd : d ∣ scale A t) : d.size ≤ scaleBits m n W := by
  have hp : 0 < scale A t := by rw [scale_eq]; exact denominator_pos A t
  exact (Nat.size_le_size (Nat.le_of_dvd hp hd)).trans (scale_size ha ht)

structure ScoreBounds (A : Basis m n) (t : Fin m → ℚ) (z : Coeff n) (W Y : ℕ) : Prop where
  positive : 0 < scale A t
  scaleWidth : (scale A t).size ≤ scaleBits m n W
  matrix : ∀ i j, (clear (scale A t) (A i j)).natAbs.size ≤ W + scaleBits m n W
  target : ∀ i, (clear (scale A t) (t i)).natAbs.size ≤ W + scaleBits m n W
  product : ∀ i j, (clear (scale A t) (A i j) * z j).natAbs.size ≤ W + scaleBits m n W + Y
  dot : ∀ i (s : Finset (Fin n)), (∑ j ∈ s, clear (scale A t) (A i j) * z j).natAbs.size ≤
    bits n + (W + scaleBits m n W + Y)
  difference : ∀ i, (residual A t (scale A t) z i).natAbs.size ≤ rowBits m n W Y
  square : ∀ i, (residual A t (scale A t) z i ^ 2).natAbs.size ≤ 2 * rowBits m n W Y
  running : ∀ s : Finset (Fin m),
    (∑ i ∈ s, residual A t (scale A t) z i ^ 2).natAbs.size ≤ scoreBits m n W Y
  final : (score A t (scale A t) z).natAbs.size ≤ scoreBits m n W Y

theorem score_bounds (ha : ∀ i j, Fits W (A i j)) (ht : ∀ i, Fits W (t i))
    (hz : Bounded z Y) : ScoreBounds A t z W Y := by
  have hd := scale_size ha ht
  have hc (i j) := CenterBits.clear_size hd (ha i j)
  have hb (i) := CenterBits.clear_size hd (ht i)
  have hp (i j) : (clear (scale A t) (A i j) * z j).natAbs.size ≤ W + scaleBits m n W + Y :=
    (mul_size ..).trans (Nat.add_le_add (hc i j) (hz j))
  have hs (i) := partial_size (hp i)
  have hr (i) : (residual A t (scale A t) z i).natAbs.size ≤ rowBits m n W Y := by
    rw [residual_eq]
    exact ScalarBounds.size_sub_int (hs i Finset.univ) ((hb i).trans (by omega))
  have hq (i) : (residual A t (scale A t) z i ^ 2).natAbs.size ≤ 2 * rowBits m n W Y := by
    rw [sq, two_mul]
    exact (mul_size ..).trans (Nat.add_le_add (hr i) (hr i))
  refine ⟨by rw [scale_eq]; exact denominator_pos A t,hd,hc,hb,hp,hs,hr,hq,partial_size hq,?_⟩
  rw [score, ← List.sum_eq_foldr, List.sum_ofFn]
  simpa only [scoreBits, sq] using partial_size hq Finset.univ

structure PushBounds (U : Change n) (z : Coeff n) (J Y : ℕ) : Prop where
  product : ∀ i j, (U i j * z j).natAbs.size ≤ J + Y
  accumulator : ∀ i (s : Finset (Fin n)), (∑ j ∈ s, U i j * z j).natAbs.size ≤ pushBits n J Y
  output : Bounded (push U z) (pushBits n J Y)

theorem push_bounds (hu : ∀ i j, (U i j).natAbs.size ≤ J) (hz : Bounded z Y) :
    PushBounds U z J Y := by
  have hp (i j) : (U i j * z j).natAbs.size ≤ J + Y :=
    (mul_size ..).trans (Nat.add_le_add (hu i j) (hz j))
  refine ⟨hp, fun i => partial_size (hp i), ?_⟩
  rw [Tiny.push_eq]
  exact fun i => partial_size (hp i) Finset.univ

/-- All codes, not just the optimum, satisfy both rectangular loop budgets. -/
theorem every_score {H : ℕ} {g : Tiny.Table m n}
    (hf : Fields A t g H) (ha : ∀ i j, Fits W (A i j)) (ht : ∀ i, Fits W (t i))
    (hu : ∀ i j, (U i j).natAbs.size ≤ J) {a : ℕ} (h : a < Tiny.leafCount n) :
    let x := decode A t g a
    let Y := pathBits n H
    Bounded x Y ∧ ScoreBounds A t x W Y ∧ PushBounds U x J Y :=
  ⟨decode_bounded hf h, score_bounds ha ht (decode_bounded hf h),
    push_bounds hu (decode_bounded hf h)⟩

theorem winner_bounds {H : ℕ} {g : Tiny.Table m n}
    (hf : Fields A t g H) (ha : ∀ i j, Fits W (A i j)) (ht : ∀ i, Fits W (t i))
    (hu : ∀ i j, (U i j).natAbs.size ≤ J) :
    let p := winner A t g
    let Y := pathBits n H
    Bounded p.vector Y ∧ p.value.natAbs.size ≤ scoreBits m n W Y ∧
      PushBounds U p.vector J Y := by
  obtain ⟨hi,hv,he,_⟩ := first_min A t g
  dsimp only
  rw [he, hv, ← score_eq]
  obtain ⟨hx,hs,hp⟩ := every_score hf ha ht hu hi
  exact ⟨hx,hs.final,hp⟩

#print axioms scaleBits
#print axioms rowBits
#print axioms scoreBits
#print axioms pushBits
#print axioms partial_size
#print axioms scale_size
#print axioms subscale_size
#print axioms push_bounds
#print axioms score_bounds
#print axioms every_score
#print axioms winner_bounds

end CVPRelease.MixedRadix
