import ExactCVP.ReleaseWalkFinishCode

/-!
# Uniform price of the physical leaf

The RAM price includes absolute jump targets and the three indirect
addresses. The ceiling uses the actual placement and the padded side.
The resulting polynomial has no dependence on the rest of the program,
the multiplier, the other pointers or the contents of scratch.
-/

namespace CVPRelease.WalkFinish

open WalkState
open LinftySVP.Algorithm (addressBits bits bits_add_bound bits_mul_bound)
open LinftySVP.Layered.Main
open VerifyBlock (bitCount bitCount_eq)

variable {base P pc : ℕ}

theorem sum_size (a b : ℕ) : (a+b).size ≤ max a.size b.size + 1 := by
  rw [← cast_bits, Nat.cast_add]
  exact bits_add_bound _ _ (le_max_left ..) (le_max_right ..)

theorem product_size (a b : ℕ) : (a*b).size ≤ a.size + b.size := by
  rw [← cast_bits, Nat.cast_mul]
  exact bits_mul_bound _ _

/-- Both the exclusive end of the third square and the actual return PC
fit a single linear expression in the input bit lengths. -/
theorem address_bound (high : 256 < base) (hp : 2 ≤ P) (h pc : ℕ) :
    addressBits (max (window h base P).hi (pc+length)) ≤ base.size + 2*P.size + pc.size := by
  have hb : 9 ≤ base.size := Nat.size_le_size (show 257 ≤ base from high)
  have hs : 2 ≤ P.size := Nat.size_le_size hp
  have square := product_size P P
  have three : (3*(P*P)).size ≤ 2 + (P*P).size := product_size 3 _
  have data := sum_size base (3*(P*P))
  have target : (pc+41).size ≤ max pc.size 6 + 1 := sum_size pc 41
  have eq : base + P*P + P*P + P*P = base + 3*(P*P) := by omega
  change (max (max 257 (base + P*P + P*P + P*P)) (pc+41)).size ≤ _
  rw [eq, Nat.max_eq_right (by omega : 257 ≤ base + 3*(P*P))]
  rcases le_total (base + 3*(P*P)) (pc+41) with low | low
  · rw [Nat.max_eq_right low]
    omega
  · rw [Nat.max_eq_left low]
    omega

/-- Maximum ticks and charged time. This is executable using the same
zero convention for bit lengths as the verifier. -/
def budget (h base P pc : ℕ) : Adaptive.Charge :=
  let a := bitCount base + 2*bitCount P + bitCount pc
  ⟨38, (1 + 3*a + Nat.pow (h+a+6) 2) * 38⟩

theorem budget_eq (h base P pc : ℕ) :
    let a := base.size + 2*P.size + pc.size
    budget h base P pc = ⟨38, (1 + 3*a + (h+a+6)^2) * 38⟩ := by
  unfold budget
  rw [bitCount_eq, bitCount_eq, bitCount_eq]
  rfl

theorem price_le (high : 256 < base) (hp : 2 ≤ P) (h pc : ℕ) :
    (window h base P).unit (pc+length) * 38 ≤ (budget h base P pc).time := by
  have bound := address_bound high hp h pc
  rw [budget_eq]
  change (1 + 3 * addressBits (max (window h base P).hi (pc+length)) +
    (h+3 + addressBits (max (window h base P).hi (pc+length)) + 3)^2) * 38 ≤
    (1 + 3 * (base.size + 2*P.size + pc.size) + (h+(base.size + 2*P.size + pc.size)+6)^2) * 38
  exact Nat.mul_le_mul_right _ (Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) _))

/-- A caller may price all its leaf sites at a common upper address. -/
theorem budget_mono {q : ℕ} (le : pc ≤ q) (h base P : ℕ) :
    (budget h base P pc).fits (budget h base P q) := by
  have := Nat.size_le_size le
  rw [budget_eq, budget_eq]
  refine ⟨le_rfl, Nat.mul_le_mul_right _ (Nat.add_le_add ?_ (Nat.pow_le_pow_left ?_ _))⟩ <;>
    omega

#print axioms sum_size
#print axioms product_size
#print axioms address_bound
#print axioms budget
#print axioms budget_eq
#print axioms price_le
#print axioms budget_mono

end CVPRelease.WalkFinish
