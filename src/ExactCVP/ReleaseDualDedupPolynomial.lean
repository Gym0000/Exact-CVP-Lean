import ExactCVP.ReleaseDualDedupPlaced

/-! # A polynomial using only input widths and the entry addresses -/

namespace CVPRelease.DualDedup

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Split (IntTable)
open DedupPayload (autoDedup dataWidth autoTicksFor autoRate)
open LabelMaterial (Pairs IdsAt idTable mids deltas)
open Edge (TableAt FitsTable)

variable {W : Window} {x y p F r m u n a k : ℕ} {s v z : Memory}
  {X Y : IntTable r m} {D : IntTable r 2}

variable {t q : State} {P : Program} {B : GroupSlice.Bases} {b : ℕ}

/-- Three additional address bits cover the whole allocation and both texts,
including the enclosing program counter. -/
theorem address_le (l : Layout x y p F r m) (pc : ℕ) {size : ℕ} (h : size ≤ 764) :
    addressBits (max (finish F r m) (pc+size)) ≤ addressBits (max F pc)+3 := by
  have := finish_le l
  have := l.high
  have cap : max (finish F r m) (pc+size) ≤ 8 * max F pc := by omega
  apply Nat.size_le.mpr
  change _ < 2^((max F pc).size + 3)
  rw [pow_add, show (2:ℕ)^3 = 8 by decide, Nat.mul_comm _ 8]
  exact cap.trans_lt (Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self _) (by decide))

/-- A single instruction price using the sum of the two row widths. -/
def price (m w z b a : ℕ) :=
  1 + 3*(a+3) + Nat.pow ((w+z)*m + m + (w+z) + b + 2*(a+3) + 3) 2

/-- There is no record count in this polynomial. -/
def polynomial (m w z b a : ℕ) :=
  price m w z b a * (303 + 13*(w+z) + 66*m + 65*((w+z+2)*m))

def pipelinePolynomial (m w z b a : ℕ) :=
  price m w z b a * ((16*m+61) + (303 + 13*(w+z) + 66*m + 65*((w+z+2)*m)))

theorem price_le {A a : ℕ} (le : A ≤ a+3) (r m w z b rate : ℕ) :
    DedupPayload.bitCost r m (max w z) b A rate ≤ (r+1)*(price m w z b a * rate) := by
  have h : max w z ≤ w+z := by omega
  have := Nat.mul_le_mul_right m h
  rw [Nat.mul_left_comm (r+1), DedupPayload.bitCost, price, DistinctRows.wordBound]
  apply Nat.mul_le_mul_right
  exact Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) 2)

theorem Returned.polynomial_time (o : Returned x y p F X Y D P t q k)
    (l : Layout x y p F r m) :
    q.time ≤ t.time + (r+1)*polynomial m (dataWidth X) (dataWidth Y) (dataWidth D)
      (addressBits (max F t.pc)) := by
  apply o.priced.trans
  unfold polynomial
  rw [← rate_eq]
  exact Nat.add_le_add_left (price_le (address_le l t.pc (size := 663) (by decide)) ..) _

theorem PipelineReturn.polynomial_time (o : PipelineReturn B F b X Y P t q k)
    (l : Layout B.outW B.outZ B.outIDs F r m) :
    q.time ≤ t.time + (r+1)*pipelinePolynomial m (dataWidth X) (dataWidth Y) b
      (addressBits (max F t.pc)) := by
  apply o.priced.trans
  unfold pipelinePolynomial
  rw [← rate_eq]
  exact Nat.add_le_add_left (price_le (address_le l t.pc le_rfl) ..) _

#print axioms address_le
#print axioms price
#print axioms polynomial
#print axioms pipelinePolynomial
#print axioms price_le
#print axioms Returned.polynomial_time
#print axioms PipelineReturn.polynomial_time

end CVPRelease.DualDedup
