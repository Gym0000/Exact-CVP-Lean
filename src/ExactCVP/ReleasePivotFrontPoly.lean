import ExactCVP.ReleasePivotFrontSpace

/-! # A single polynomial for time, temporary bit lengths and space growth -/

namespace CVPRelease.PivotFront

/-- Only the bit lengths of the two base addresses enter the polynomial. -/
def scale (F n w pc : ℕ) := n + w + F.size + pc.size + 12

theorem polynomial (F n w pc : ℕ) :
    let S := scale F n w pc
    addressWidth F n pc ≤ 2*S ∧ operandWidth F n w pc + 1 ≤ 5*S^2 ∧
    ticks n w ≤ 148*S^16 ∧ rate F n w pc ≤ 32*S^4 ∧ fee F n w pc ≤ 4736*S^20 := by
  intro S
  have big : n+w+F.size+pc.size+12 ≤ S := le_rfl
  have pos : 0 < S := by omega
  have sq : S ≤ S^2 := Nat.le_self_pow (by decide) _
  have fourth : S ≤ S^4 := Nat.le_self_pow (by decide) _
  have high : S^2 ≤ S^16 := Nat.pow_le_pow_right pos (by decide)
  have addr : addressWidth F n pc ≤ 2*S := by
    have size : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
    unfold addressWidth
    omega
  have quad (a b : ℕ) (ha : a ≤ S) (hb : b ≤ S) : a*b ≤ S^2 :=
    (Nat.mul_le_mul ha hb).trans_eq (pow_two _).symm
  have word : operandWidth F n w pc + 1 ≤ 5*S^2 := by
    have := quad n (w+2) (by omega) (by omega)
    unfold operandWidth width
    omega
  have dur : ticks n w ≤ 148*S^16 := by
    have enc : 1+n*(w+1)+2 ≤ S^2 := by
      have := quad (n+3) (w+1) (by omega) (by omega)
      rw [Nat.add_mul] at this
      omega
    have pow : (1+n*(w+1)+2)^8 ≤ S^16 :=
      (Nat.pow_le_pow_left enc 8).trans_eq (pow_mul S 2 8).symm
    have nn := quad n n (by omega) (by omega)
    rw [ticks,Nat.mul_assoc 39 n n]
    omega
  have price : rate F n w pc ≤ 32*S^4 := by
    have bill : (operandWidth F n w pc + 1)^2 ≤ 25*S^4 :=
      (Nat.pow_le_pow_left word 2).trans_eq (by ring)
    unfold rate
    omega
  exact ⟨addr,word,dur,price,(Nat.mul_le_mul price dur).trans_eq (by ring)⟩

#print axioms polynomial

end CVPRelease.PivotFront
