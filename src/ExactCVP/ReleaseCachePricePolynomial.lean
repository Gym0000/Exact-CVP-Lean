import ExactCVP.ReleaseCachePriceScalar

/-!
# Natural polynomial witnesses and substitution at rate zero

Degrees here refer to the common scalar before substituting a caller's
size bound. The witnesses evaluate to the stated functions at every input.
-/

namespace CVPRelease.CachePrice

open CVP.Parameters (Cost HasRate)
open LinkRate (mul_zero_rate const_rate)
open Polynomial (eval natDegree)

/-- A nonnegative polynomial together with its two substitution rules. -/
structure Poly (f : ℕ → ℕ) (d : ℕ) : Prop where
  witness : ∃ p : Polynomial ℕ, p.natDegree ≤ d ∧ ∀ b, p.eval b = f b
  mono : Monotone f
  rate : ∀ {B : Cost}, HasRate B 0 → HasRate (fun n L => f (B n L)) 0

namespace Poly

variable {f g : ℕ → ℕ} {d e : ℕ}

theorem input : Poly (fun b => b) 1 :=
  ⟨⟨Polynomial.X, by simp, by simp⟩, monotone_id, fun h => h⟩

theorem const (k : ℕ) : Poly (fun _ => k) 0 :=
  ⟨⟨Polynomial.C k, by simp, by simp⟩, monotone_const, fun _ => const_rate k⟩

theorem add (a : Poly f d) (b : Poly g e) :
    Poly (fun x => f x + g x) (max d e) := by
  obtain ⟨p,hp,fp⟩ := a.witness
  obtain ⟨q,hq,gq⟩ := b.witness
  exact ⟨⟨p+q, Polynomial.natDegree_add_le_of_le hp hq,
    fun x => by rw [Polynomial.eval_add, fp, gq]⟩,
    fun _ _ h => Nat.add_le_add (a.mono h) (b.mono h),
    fun h => (a.rate h).add (b.rate h)⟩

theorem mul (a : Poly f d) (b : Poly g e) :
    Poly (fun x => f x * g x) (d+e) := by
  obtain ⟨p,hp,fp⟩ := a.witness
  obtain ⟨q,hq,gq⟩ := b.witness
  exact ⟨⟨p*q, Polynomial.natDegree_mul_le_of_le hp hq,
    fun x => by rw [Polynomial.eval_mul, fp, gq]⟩,
    fun _ _ h => Nat.mul_le_mul (a.mono h) (b.mono h),
    fun h => mul_zero_rate (a.rate h) (b.rate h)⟩

theorem pow (a : Poly f d) (k : ℕ) : Poly (fun x => f x ^ k) (k*d) := by
  obtain ⟨p,hp,fp⟩ := a.witness
  exact ⟨⟨p^k, Polynomial.natDegree_pow_le_of_le k hp,
    fun x => by rw [Polynomial.eval_pow, fp]⟩,
    fun _ _ h => Nat.pow_le_pow_left (a.mono h) k,
    fun h => SvcRate.pow_rate (a.rate h) k⟩

theorem comp (a : Poly f d) (b : Poly g e) : Poly (fun x => f (g x)) (d*e) := by
  obtain ⟨p,hp,fp⟩ := a.witness
  obtain ⟨q,hq,gq⟩ := b.witness
  exact ⟨⟨p.comp q, Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul hp hq),
    fun x => by rw [Polynomial.eval_comp, gq, fp]⟩,
    a.mono.comp b.mono, fun h => a.rate (b.rate h)⟩

theorem scale (k : ℕ) (a : Poly f d) : Poly (fun x => k * f x) d := by
  simpa only [zero_add] using (const k).mul a

end Poly

open CVPRelease.CachePrice.Poly (input const scale)

theorem gram_poly : Poly gram 2 := by
  have n := input.add (const 1)
  exact ((input.add (n.mul n)).add (n.mul (input.add (scale 2 input)))).add (const 1)

theorem fields_poly : Poly fields 2 := (scale 2 gram_poly).add input

theorem layerWidth_poly : Poly (fun b => LayerCache.width b b b b) 3 := by
  have n := input.add (const 1)
  have g := ((gram_poly.add (n.mul n)).add (n.mul (input.add (scale 2 gram_poly)))).add (const 1)
  exact ((scale 3 gram_poly).add input).add (scale 3 g)

theorem layerSteps_poly : Poly (fun b => LayerCache.stepPoly b b) 3 := by
  have x := input
  have n := x.add (const 1)
  have sq := x.mul x
  have copy := scale 16 (n.mul x)
  have col := (scale 23 x).add (const 17)
  have ten := scale 10 x
  have twice := scale 2 x
  have r := ten.add (const 25)
  have cut := (((copy.add ((x.mul ((twice.add x).add (const 1))).mul col)).add
    (twice.mul r)).add (const 18))
  have pre := ((cut.add (scale 12 sq)).add (scale 8 x)).add (const 49)
  have tail := (sq.mul (ten.add (const 13))).add (x.mul r)
  have build := (((copy.add ((x.mul n).mul col)).add
    (twice.mul (ten.add (const 24)))).add (scale 2 tail)).add (const 66)
  exact pre.add build

theorem layerFee_poly : Poly layerFee 9 := by
  have x := input
  have a := (((x.add x).add (scale 2 x)).add x).add (const 10)
  have word := ((layerWidth_poly.add a).add (const 2)).add (const 1)
  exact (((const 1).add (scale 3 a)).add (word.pow 2)).mul layerSteps_poly

theorem layerRoom_poly : Poly layerRoom 2 := by
  have x := input
  have r := (x.add (const 1)).mul x
  exact (r.add (scale 2 r)).add (((x.mul x).add (scale 3 x)).add (const 1))

theorem spineFee_poly : Poly spineFee 16 := by
  have x := input
  have a := (scale 9 x).add (const 41)
  have e := x.add (const 2)
  have fourth := scale 24 (e.pow 4)
  have h := (scale 3 fields_poly).add (x.mul ((fourth.add (scale 4 e)).add (const 4)))
  have w := (((scale 7 h).add e).add fourth).add (const 1)
  have scan := ((const 23).add (scale 6 e)).add ((e.pow 3).mul ((const 47).add (scale 34 x)))
  have norm := (const 20).add (scale 12 ((scale 7 w).add (const 5)))
  have round := (((const 39).add scan).add norm).add (const 34)
  have steps := (const 2).add (((x.add (const 1)).mul round).add (const 3))
  have word := (((scale 36 w).add (const 16)).add a).add (const 3)
  exact (((const 1).add (scale 3 a)).add (word.pow 2)).mul steps

theorem spineRoom_poly : Poly spineRoom 1 := scale 6 (input.add (const 1))

theorem cursorBits_poly : Poly cursorBits 1 := (scale 7 input).add (const 10)

theorem public_poly : Poly InputBounds.W 41 := by
  rw [show InputBounds.W = fun L => 2^40 * InputBounds.base L ^ 41 from funext InputBounds.W_def]
  exact scale (2^40) ((scale 4 (input.add (const 1))).pow 41)

variable {B : Cost}

theorem layerFee_rate (hb : HasRate B 0) : HasRate (fun n L => layerFee (B n L)) 0 :=
  layerFee_poly.rate hb

theorem layerRoom_rate (hb : HasRate B 0) : HasRate (fun n L => layerRoom (B n L)) 0 :=
  layerRoom_poly.rate hb

theorem spineFee_rate (hb : HasRate B 0) : HasRate (fun n L => spineFee (B n L)) 0 :=
  spineFee_poly.rate hb

theorem spineRoom_rate (hb : HasRate B 0) : HasRate (fun n L => spineRoom (B n L)) 0 :=
  spineRoom_poly.rate hb

theorem rates (hb : HasRate B 0) :
    HasRate (fun n L => layerFee (B n L)) 0 ∧
    HasRate (fun n L => layerRoom (B n L)) 0 ∧
    HasRate (fun n L => spineFee (B n L)) 0 ∧
    HasRate (fun n L => spineRoom (B n L)) 0 ∧
    HasRate (fun n L => cursorBits (B n L)) 0 ∧
    HasRate (fun n L => fields (B n L)) 0 :=
  ⟨layerFee_rate hb,layerRoom_rate hb,spineFee_rate hb,spineRoom_rate hb,
    cursorBits_poly.rate hb,fields_poly.rate hb⟩

#print axioms Poly.comp
#print axioms layerFee_poly
#print axioms layerRoom_poly
#print axioms spineFee_poly
#print axioms spineRoom_poly
#print axioms public_poly
#print axioms rates

end CVPRelease.CachePrice
