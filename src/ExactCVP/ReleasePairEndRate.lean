import ExactCVP.ReleasePairEndStage

/-! # The additive charge in binary widths -/
namespace CVPRelease.PairEnd

open LinftySVP.Algorithm (Memory State Program bits)
open CVP.Parameters (Schedule Cost HasRate Fits)
open LinkRate (const_rate scale_rate length_rate mul_zero_rate)
open OrientFork (Request)

variable {m n L B : ℕ} {r : Request m n} {u : Memory} {c : Schedule} {ρ δ : ℝ}

/-- The address operand is the first fresh word of the nested call.
The other nonconstant word in the two link fragments is signed. -/
theorem fee_eq (r : Request m n) (u : Memory) :
    fee r u = (28 + (m.size + n.size + r.u.size + r.v.size + r.F.size +
      r.c.q.size + r.c.h.size + 12)^2)*13 +
    (1 + 3*(r.F+1).size + (bits (u 257)+(r.F+1).size+3)^2)*10 := by
  unfold fee setupFee transferFee saveFee frameFee width
  rw [Nat.add_assoc]
  simp only [← Nat.mul_add]

/-- At rank zero a count may be large despite a table of zero words. -/
def inputWidth (r : Request m n) (u : Memory) :=
  max (max r.F.size (bits (u 257))) (max r.u.size r.v.size)

def polynomial (c : Schedule) (B : ℕ) :=
  (28 + (5*B + c.q.size + c.h.size + 12)^2)*13 +
    (1 + 3*(B+1) + (B+(B+1)+3)^2)*10

theorem fee_bound (e : Entry r u) (cap : inputWidth r u ≤ B) :
    fee r u ≤ polynomial r.c B := by
  have hm : m.size ≤ r.F.size :=
    Nat.size_le_size ((Nat.le_add_left ..).trans e.layout.target.bound)
  have hn : n.size ≤ r.F.size :=
    Nat.size_le_size ((Nat.le_add_left ..).trans e.layout.shift.bound)
  unfold inputWidth at cap
  have ptr : (r.F+1).size ≤ B+1 := ScalarBounds.size_add (by omega)
    ((by decide : (1 : ℕ).size ≤ (265 : ℕ).size).trans ((Nat.size_le_size e.free).trans (by omega)))
  rw [fee_eq, polynomial]
  gcongr <;> omega

theorem positive_width (e : Entry r u) (pos : 0 < n) :
    inputWidth r u = max r.F.size (bits (u 257)) := by
  have count {p k : ℕ} (a : DenseFeed.Region r.F p (k*n)) : k.size ≤ r.F.size :=
    Nat.size_le_size ((Nat.le_mul_of_pos_right _ pos).trans ((Nat.le_add_left ..).trans a.bound))
  exact max_eq_left ((max_le (count e.layout.xs) (count e.layout.ys)).trans (le_max_left ..))

theorem fee_positive (e : Entry r u) (pos : 0 < n) (free : r.F.size ≤ B)
    (link : bits (u 257) ≤ B) : fee r u ≤ polynomial r.c B := by
  apply fee_bound e
  rw [positive_width e pos]
  exact max_le free link

/-- An arbitrary caller-supplied rate-zero envelope for the widths suffices. -/
def budget (c : Schedule) (W : Cost) : Cost := fun n L => polynomial c (W n L)

theorem rate (c : Schedule) {W : Cost} (h : HasRate W 0) : HasRate (budget c W) 0 := by
  have k := const_rate
  have base := (((scale_rate 5 h).add (k c.q.size)).add (k c.h.size)).add (k 12)
  have ptr := h.add (k 1)
  have stack := ((k 1).add (scale_rate 3 ptr)).add (SvcRate.pow_rate ((h.add ptr).add (k 3)) 2)
  exact (mul_zero_rate ((k 28).add (SvcRate.pow_rate base 2)) (k 13)).add
    (mul_zero_rate stack (k 10))

theorem binary_rate (c : Schedule) : HasRate (fun _ L => polynomial c L) 0 :=
  rate c length_rate

theorem pointer_rate (fit : Fits c ρ δ) : HasRate (budget c (FilterPrice.pointers c)) 0 :=
  rate c (FilterPrice.pointers_rate fit)

theorem price_bound {s : State} (e : Entry r s.mem) (cap : inputWidth r s.mem ≤ B)
    (P Z : Program) (K : ℕ) :
    price r P Z K s ≤ polynomial r.c B + OrientLink.price (nested r) P Z K (s.pc+18) :=
  Nat.add_le_add_right (fee_bound e cap) _

#print axioms fee_eq
#print axioms fee_bound
#print axioms fee_positive
#print axioms rate
#print axioms binary_rate
#print axioms pointer_rate
#print axioms price_bound
end CVPRelease.PairEnd
