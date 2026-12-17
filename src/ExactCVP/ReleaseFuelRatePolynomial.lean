import ExactCVP.ReleaseFuelRateRelease

/-! # Algebraic degree of the common single-call multiplier -/
namespace CVPRelease.FuelRate

private def Poly (f : ℕ → ℕ) (d : ℕ) : Prop :=
  ∃ p : Polynomial ℕ, p.natDegree ≤ d ∧ ∀ w, p.eval w = f w

private theorem lit (a : ℕ) : Poly (fun _ => a) 0 :=
  ⟨Polynomial.C a,by simp,fun _ => Polynomial.eval_C⟩

private theorem Poly.add {f g : ℕ → ℕ} {a b : ℕ} (h : Poly f a) (k : Poly g b) :
    Poly (fun x => f x + g x) (max a b) := by
  obtain ⟨p,hp,fp⟩ := h
  obtain ⟨q,hq,fq⟩ := k
  exact ⟨p+q,(Polynomial.natDegree_add_le ..).trans (max_le_max hp hq),
    fun x => by rw [Polynomial.eval_add,fp,fq]⟩

private theorem Poly.mul {f g : ℕ → ℕ} {a b : ℕ} (h : Poly f a) (k : Poly g b) :
    Poly (fun x => f x * g x) (a+b) := by
  obtain ⟨p,hp,fp⟩ := h
  obtain ⟨q,hq,fq⟩ := k
  exact ⟨p*q,Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp hq),
    fun x => by rw [Polynomial.eval_mul,fp,fq]⟩

/-- Multiplying the per-instruction price by the reduction tick count
raises the degree bound to nine. The five copies use degree two. -/
theorem unit_polynomial :
    ∃ p : Polynomial ℕ, p.natDegree ≤ 9 ∧ ∀ w, p.eval w = unit w := by
  have x : Poly (fun z => z) 1 := ⟨Polynomial.X,by simp,fun _ => Polynomial.eval_X⟩
  have pair := x.add x
  have square := x.mul x
  have cube := square.mul x
  have B := (((pair.add ((lit 2).mul ((lit 1).add cube))).add x).add pair).add (lit 4)
  have ptr := ((x.add ((lit 3).mul square)).add x).add (lit 106)
  have y := (B.add ptr).add (lit 3)
  have fee := ((lit 1).add ((lit 3).mul ptr)).add (y.mul y)
  have ticks := ((((lit 75).add ((lit 9).mul square)).add ((lit 7).mul cube)).add
    ((lit 7).mul x)).add ((lit 19).mul pair)
  have z := ((pair.add x).add x).add (lit 12)
  have copies := ((lit 28).add (z.mul z)).mul (lit 5)
  have first : Poly frontUnit 9 := by
    unfold Poly
    simp only [frontUnit,CorrFuel.timeBudget,CorrFuel.charge,CorrFuel.ticks_eq,Nat.pow_eq,sq]
    exact (fee.mul ticks).add copies
  have last : Poly FinishRate.unit 8 := FinishRate.unit_polynomial
  exact first.add last

/-- A single polynomial works simultaneously for every layout, every
raw representation and every possible return length. -/
theorem polynomial :
    ∃ p : Polynomial ℕ, p.natDegree ≤ 9 ∧ ∀ c : Call,
      c.price ≤ (c.R+1)*(c.K+1)*(correctionCap c+1)*p.eval (inputBits c) := by
  obtain ⟨p,hp,eq⟩ := unit_polynomial
  exact ⟨p,hp,fun c => by rw [eq]; exact price_le c⟩

#print axioms unit_polynomial
#print axioms polynomial

end CVPRelease.FuelRate
