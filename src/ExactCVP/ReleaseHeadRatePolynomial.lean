import ExactCVP.ReleaseHeadRateJob

/-! # Fixed degrees, monotonicity and rates

A certificate tracks an upper bound on the degree, with nonnegative
integer coefficients. It gives a numerical monomial bound as well as
closure under substitution of arbitrary rate-zero costs.
-/

namespace CVPRelease.HeadRate

open CVP.Parameters

inductive Poly : (ℕ → ℕ) → ℕ → Prop where
  | C (c : ℕ) : Poly (fun _ => c) 0
  | X : Poly (fun x => x) 1
  | add {f g : ℕ → ℕ} {d k : ℕ} (u : Poly f d) (v : Poly g k) :
      Poly (fun x => f x + g x) (max d k)
  | mul {f g : ℕ → ℕ} {d k : ℕ} (u : Poly f d) (v : Poly g k) :
      Poly (fun x => f x * g x) (d+k)
  | pow {f : ℕ → ℕ} {d : ℕ} (u : Poly f d) (k : ℕ) :
      Poly (fun x => Nat.pow (f x) k) (d*k)

namespace Poly
variable {f : ℕ → ℕ} {d : ℕ}

theorem mono (h : Poly f d) : Monotone f := by
  induction h with
  | C => exact monotone_const
  | X => exact monotone_id
  | add _ _ a b => exact fun _ _ h => Nat.add_le_add (a h) (b h)
  | mul _ _ a b => exact fun _ _ h => Nat.mul_le_mul (a h) (b h)
  | pow _ k a => exact fun _ _ h => Nat.pow_le_pow_left (a h) k

theorem bound (h : Poly f d) (x : ℕ) : f x ≤ f 1 * (x+1)^d := by
  induction h with
  | C => simp
  | X => simp
  | @add f g m n _ _ a b =>
    rw [Nat.add_mul]
    exact Nat.add_le_add
      (a.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left ..))))
      (b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right ..))))
  | mul _ _ a b =>
    rw [pow_add,mul_mul_mul_comm]
    exact Nat.mul_le_mul a b
  | pow _ k a =>
    simp only [Nat.pow_eq,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left a k

theorem power_rate {B : Cost} (hb : HasRate B 0) (k : ℕ) :
    HasRate (fun n L => B n L ^ k) 0 := by
  induction k with
  | zero => simpa only [pow_zero] using LinkRate.const_rate 1
  | succ k ih =>
    simp only [pow_succ]
    exact LinkRate.mul_zero_rate ih hb

theorem rate (h : Poly f d) {B : Cost} (hb : HasRate B 0) :
    HasRate (fun n L => f (B n L)) 0 :=
  (LinkRate.scale_rate (f 1) (power_rate (LinkRate.succ_rate le_rfl hb) d)).mono
    fun _ _ => h.bound _

theorem field : Poly fieldBound 12 :=
  (C 16).mul ((((C 4).mul X).add (X.add (((C 2).mul X).mul ((C 24).mul X)))).add (C 1) |>.pow 6)

theorem cache : Poly cacheBound 4 := by
  have w := (C 4).mul ((X.add (C 1)).pow 3)
  have n := X.add (C 1)
  have g := ((w.add (n.mul n)).add (n.mul (X.add ((C 2).mul w)))).add (C 1)
  exact ((C 2).mul g).add X

theorem lines : Poly lineBound 4 := (cache.add ((C 4).mul X)).add (C 6)

theorem rows : Poly rowBound 6 := by
  have a := ((C 24).mul (X.pow 2)).add (((C 24).mul X).mul lines)
  have t := ((a.add ((C 63).mul X)).add ((C 24).mul lines)).add (C 68)
  exact (X.mul t).add (C 7)

theorem stride : Poly strideBound 12 :=
  ((((C 4).mul field).add ((C 6).mul (X.pow 3))).add X).add (C 91)

theorem ports : Poly portBound 12 :=
  ((((C 19).mul X).add stride).add (X.pow 3)).add (C 49)

theorem drawSteps : Poly (fun b => MatrixDraw.stepBound b b) 2 :=
  ((((C 30).mul (X.mul X)).add ((C 19).mul X)).add ((C 5).mul X)).add (C 59)

theorem steps : Poly stepBound 6 := by
  have w := (((C 2).mul X).add (X.pow 3)).add (C 3)
  exact (C 8).add (drawSteps.add ((C 14).add ((C 12).add
    (rows.add ((C 29).add ((C 7).mul w))))))

theorem copy (h : Poly f d) (k : ℕ) : Poly (fun x => copyPrice (f x) k) (d*2) := by
  simpa only [copyPrice, max_eq_left (Nat.zero_le d), zero_max, Nat.add_zero] using
    ((C 28).add ((h.add (C 12)).pow 2)).mul (C k)

theorem wire : Poly wirePrice 24 := by
  have a := ((X.add (X.add (C 9))).add ((C 2).mul X)).add (C 8)
  have z := (((X.add (C 1)).add (C 16)).add a).add (C 3)
  have draw := (((C 1).add ((C 3).mul a)).add (z.pow 2)).mul drawSteps
  exact ((((C 7).mul X).copy 8).add draw).add
    (((((C 8).mul X).add (C 4)).add stride).copy 14)

theorem scan : Poly scanPrice 14 := by
  have a := ((lines.add ((C 2).mul X)).add (C 5)).add (X.add (C 10))
  have z := ((((lines.add lines).add X).add (C 1)).add a).add (C 3)
  exact (((C 1).add ((C 3).mul a)).add (z.pow 2)).mul rows

theorem port : Poly portPrice 36 :=
  (((C 1).add ((C 3).mul ports)).add ((ports.add (C 1)).pow 2)).mul
    ((C 29).add ((C 7).mul ports))

theorem clock : Poly clockBound 36 :=
  ((wire.add ((((C 5).mul X).add (C 4)).copy 12)).add scan).add port

theorem prepare : Poly prepareBound 36 := steps.add clock

theorem tape : Poly tapeBound 19 := by
  have p := X.pow 3
  have front := (p.add (C 2)).mul ((((C 2).mul X).add p).add (C 3))
  have attempts := (C 774840978).mul ((p.add (C 3)).pow 2)
  have back := attempts.mul ((field.add ((C 4).mul p)).add (C 42))
  exact front.add (X.mul back)

theorem allocation : Poly allocationBound 19 := by
  have a := (((C 2).mul (X.mul X)).add (X.mul X)).add X
  exact ((a.add (X.mul ((C 2).add ((C 2).mul X)))).add tape).add X

theorem address : Poly addressBound 12 := (ports.add ((C 2).mul X)).add (C 1)

theorem word : Poly wordBound 13 := by
  have g := (X.mul (((X.add field).add (X.pow 3)).add (C 4))).add (C 1)
  exact ((C 2).mul ((X.add g).add (X.add (C 2)))).add X

theorem radius : Poly radiusBound 12 :=
  (((((C 9).mul ports).add ((C 6).mul X)).add (X.pow 3)).add field).add (C 16)

end Poly

/-- A single monotone scalar envelope. The output allocation k*n
is kept separate even if the caller uses this combined estimate. -/
def scalar (b : ℕ) :=
  prepareBound b + wordBound b + fieldBound b + b + radiusBound b +
    tapeBound b + allocationBound b + addressBound b + portBound b

theorem polynomial : Poly scalar 36 :=
  (((((((Poly.prepare.add Poly.word).add Poly.field).add Poly.X).add Poly.radius).add
    Poly.tape).add Poly.allocation).add Poly.address).add Poly.ports

theorem scalar_mono : Monotone scalar := polynomial.mono

theorem scalar_le (b : ℕ) : scalar b ≤ scalar 1 * (b+1)^36 := polynomial.bound b

theorem scalar_rate {B : Cost} (h : HasRate B 0) :
    HasRate (fun n L => scalar (B n L)) 0 := polynomial.rate h

#print axioms scalar
#print axioms Poly.mono
#print axioms Poly.bound
#print axioms Poly.rate
#print axioms Poly.prepare
#print axioms Poly.tape
#print axioms Poly.allocation
#print axioms Poly.radius
#print axioms Poly.word
#print axioms polynomial
#print axioms scalar_mono
#print axioms scalar_le
#print axioms scalar_rate

end CVPRelease.HeadRate
