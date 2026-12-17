import ExactCVP.ReleaseLayerPriceFee

/-! # Uniform rates of the scalar polynomials and of families of actual prefixes -/

namespace CVPRelease.LayerPrice

open CVP.Parameters (Cost HasRate)
open LinkRate (const_rate scale_rate mul_zero_rate succ_rate addressBits_rate)
open SvcRate (pow_rate)
open ForestArgs (Args)
open GramCore (Data Column)
open PickScan (Fraction)
open Spec (Coeff)
open LayerTables (Context plan prefixFee)

variable {u v w : Cost}

theorem S_rate (h : HasRate w 0) : HasRate (fun n L => S (w n L)) 0 :=
  (((mul_zero_rate (scale_rate 2 (h.add (const_rate 1))) h).add
    (mul_zero_rate h h)).add (scale_rate 4 h)).add (h.add (const_rate 5))

theorem cursor_rate (h : HasRate w 0) : HasRate (fun n L => cursor (w n L)) 0 :=
  ((h.add (const_rate 1)).add (S_rate h)).add (const_rate 1)

theorem depth_rate (h : HasRate w 0) : HasRate (fun n L => depth (w n L)) 0 :=
  mul_zero_rate (scale_rate 24 (scale_rate 2 h)) h

theorem raw_rate (h : HasRate w 0) : HasRate (fun n L => raw (w n L)) 0 :=
  ((scale_rate 4 h).add (depth_rate h)).add (const_rate 2)

theorem move_rate (steps : ℕ) (h : HasRate w 0) :
    HasRate (fun n L => move steps (w n L)) 0 :=
  mul_zero_rate ((const_rate 28).add (pow_rate (h.add (const_rate 12)) 2)) (const_rate steps)

theorem unit_rate (a : HasRate u 0) (b : HasRate v 0) :
    HasRate (fun n L => WindowTable.unitPoly (u n L) (v n L)) 0 :=
  ((const_rate 1).add (scale_rate 3 a)).add
    (pow_rate (((b.add a).add (const_rate 2)).add (const_rate 1)) 2)

theorem prepare_rate (h : HasRate w 0) : HasRate (fun n L => prepare (w n L)) 0 := by
  have width := (((scale_rate 32 ((const_rate 40).add (scale_rate 8 h))).add
    (depth_rate h)).add (scale_rate 4 h)).add (const_rate 2)
  have setup := (const_rate 4).add (((const_rate 1).add
    ((mul_zero_rate (scale_rate 2 h) (const_rate 7)).add (const_rate 3))).add (const_rate 6))
  have pow := (const_rate 1).add ((mul_zero_rate (depth_rate h) (const_rate 6)).add (const_rate 3))
  have ticks := setup.add ((const_rate 12).add ((const_rate 3).add (pow.add (const_rate 3))))
  exact (mul_zero_rate (unit_rate (h.add (const_rate 11)) width) ticks).add
    (move_rate 10 (scale_rate 9 h))

theorem field_rate (a : HasRate u 0) (b : HasRate v 0) (h : HasRate w 0) :
    HasRate (fun n L => GramActual.field (u n L) (v n L) (w n L)) 0 := by
  have rank := b.add (const_rate 1)
  exact ((h.add (mul_zero_rate rank rank)).add
    (mul_zero_rate rank (a.add (scale_rate 2 h)))).add (const_rate 1)

theorem quartic_rate (h : HasRate w 0) :
    HasRate (fun n L => WeightJoin.quartic (w n L)) 0 := by
  have square := scale_rate 4096 (pow_rate ((scale_rate 2 h).add (const_rate 8)) 2)
  have more := h.add (const_rate 1)
  exact ((square.add (scale_rate 10 more)).add
    (pow_rate ((square.add (scale_rate 20 more)).add (const_rate 2)) 2)).add (const_rate 1)

theorem joined_rate (h : HasRate w 0) :
    HasRate (fun n L => let a := w n L
      WindowTable.joinedWidth a a a a a a a (raw a)) 0 := by
  have g := field_rate h h h
  have prec := (h.add (pow_rate h 3)).add (const_rate 3)
  have left := ((((((((scale_rate 3 g).add h).add h).add (raw_rate h)).add h).add h).add
    (mul_zero_rate h h)).add (pow_rate h 3)).add (const_rate 3)
  have inner := ((((scale_rate 4 (g.add h)).add (scale_rate 2 h)).add h).add (const_rate 2)).add
    (scale_rate 2 (g.add h))
  exact left.add (quartic_rate ((((scale_rate 2 inner).add (raw_rate h)).add
    (const_rate 1)).add prec))

theorem steps_rate (h : HasRate w 0) :
    HasRate (fun n L => let a := w n L
      WeightFrame.stepPoly a a a a (raw a)) 0 := by
  have second := mul_zero_rate (mul_zero_rate h (((scale_rate 2 h).add h).add (const_rate 1)))
    ((scale_rate 23 h).add (const_rate 17))
  have cut := (((scale_rate 16 (mul_zero_rate (h.add (const_rate 1)) h)).add second).add
    (mul_zero_rate (scale_rate 2 h) ((scale_rate 10 h).add (const_rate 25)))).add (const_rate 18)
  have step := (((((cut.add (scale_rate 12 (mul_zero_rate h h))).add (scale_rate 8 h)).add
    (scale_rate 7 h)).add (scale_rate 12 (raw_rate h))).add (const_rate 66)).add (scale_rate 8 h)
  have prec := (h.add (pow_rate h 3)).add (const_rate 3)
  have tail := ((mul_zero_rate h ((scale_rate 10 h).add (const_rate 17))).add
    (scale_rate 201 prec)).add (const_rate 596)
  exact (step.add tail).add (const_rate 10)

theorem weights_rate (h : HasRate w 0) : HasRate (fun n L => weights (w n L)) 0 := by
  have addr := (((((h.add h).add h).add h).add (h.add (const_rate 11))).add (const_rate 10)).add
    (const_rate 1)
  exact mul_zero_rate (unit_rate addr (joined_rate h)) (steps_rate h)

theorem chart_rate (h : HasRate w 0) : HasRate (fun n L => chart (w n L)) 0 := by
  have j := (depth_rate h).add (const_rate 1)
  have group := (((scale_rate 2 h).add (raw_rate h)).add j).add (const_rate 16)
  have addr := (((((cursor_rate h).add (h.add (const_rate 11))).add
    (mul_zero_rate h h)).add (scale_rate 4 h)).add j).add (const_rate 17)
  have width := ((((scale_rate 4 group).add (scale_rate 6 (pow_rate h 3))).add h).add
    (const_rate 91)).add (scale_rate 3 h)
  have price := ((const_rate 1).add (scale_rate 3 addr)).add
    (pow_rate ((width.add addr).add (const_rate 3)) 2)
  have ticks := (((const_rate 99).add (scale_rate 12 (raw_rate h))).add (scale_rate 5 j)).add
    (mul_zero_rate h (((scale_rate 8 h).add (scale_rate 104 group)).add (const_rate 120)))
  exact mul_zero_rate price ticks

theorem R_rate (h : HasRate w 0) : HasRate (fun n L => R (w n L)) 0 :=
  (((prepare_rate h).add (weights_rate h)).add
    ((move_rate 4 (h.add (raw_rate h))).add (chart_rate h))).add (move_rate 2 (cursor_rate h))

/-- A varying dimension, cache and list can be chosen separately at each
rank and input length. No uniformity of those choices is required. -/
structure Instance where
  x : Args
  m : ℕ
  k : ℕ
  p : Fraction
  X : Data m (15*x.d+x.tail)
  y : Column m
  D : ℤ
  g : ℕ
  ch : ℕ
  G : ℕ
  pc : ℕ
  xs : List (Coeff (15*x.d+x.tail-k))
  ctx : Context x p G xs.length m k

namespace Instance
variable (a : Instance)

def Fits (b : ℕ) := Bounds a.x a.X a.y a.D a.g a.ch a.k a.G a.xs a.p a.pc b

def fee := prefixFee a.x a.p a.X a.y a.D a.g a.ch a.k a.G a.xs a.ctx a.pc

def growth := (plan a.x a.p a.G a.xs.length a.m a.k a.ctx).next - a.x.f

theorem pointwise {b : ℕ} (hb : a.Fits b) :
    a.fee ≤ (a.xs.length+1)*R b ∧ a.growth ≤ (a.xs.length+1)*S b :=
  ⟨prefix_le a.ctx hb, Nat.sub_le_iff_le_add'.mpr (capacity a.ctx hb.shape).2.2.2⟩

end Instance

/-- Counting children can contribute a nonzero rate. Neither the old
frontier nor the count needs to be polynomially bounded in value. -/
theorem family_rate {ρ : ℝ} (A : ℕ → ℕ → Instance) (hw : HasRate w 0)
    (bound : ∀ n L, (A n L).Fits (w n L)) (hr : 0 ≤ ρ)
    (count : HasRate (fun n L => (A n L).xs.length) ρ) :
    HasRate (fun n L => (A n L).fee) ρ ∧ HasRate (fun n L => (A n L).growth) ρ :=
  ⟨(mul_zero_rate (succ_rate hr count) (R_rate hw)).mono
      (fun n L => ((A n L).pointwise (bound n L)).1),
    (mul_zero_rate (succ_rate hr count) (S_rate hw)).mono
      (fun n L => ((A n L).pointwise (bound n L)).2)⟩

#print axioms S_rate
#print axioms prepare_rate
#print axioms weights_rate
#print axioms chart_rate
#print axioms R_rate
#print axioms family_rate
end CVPRelease.LayerPrice
