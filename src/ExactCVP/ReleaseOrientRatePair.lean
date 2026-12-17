import ExactCVP.ReleaseOrientRateWidths

/-! # The two adapters, kernels, and fixed spill frame -/
namespace CVPRelease.OrientRate

open CVP.Parameters (Schedule)
open LinftySVP.Algorithm (Program State)
open OrientFork (Request)
open OrientLink (data width limit slot bound)
open DenseFeed (Side)
open OrderPair (atFree cap cut)
open OrientSwitch (densePC exitPC)

variable {m n s pc len f w j k : ℕ} {r : Request m n} {P Z : Program}

/-- A common charge for either order including the 66 instructions that
install its original arguments. -/
def side (c : Schedule) (Z : Program) (K n s w : ℕ) :=
  (28 + Nat.pow (8*w+12) 2)*66 +
    (Meter.limit c n+s+s+1)*KernelFee.Unit c Z K n w

/-- The prologue and each publication are paid separately. -/
def pair (c : Schedule) (Z : Program) (K n s w : ℕ) :=
  let step := side c Z K n s w
  let publish := OrderFrame.fee 49 (8*w) w
  OrderFrame.fee 44 (8*w) w + (step + (publish + (step + publish)))

/-- The two copies of the precise join estimate are the doubled term
in the kernel bound. Its argument is the sum of the seven widths. -/
theorem sideCost_le {D : GroupGate.Data m n}
    (h : KernelFee.Sizes D k pc len w) (Z : Program) (K : ℕ) :
    OrderSide.sideCost D Z len K k pc ≤ D.factor * KernelFee.Unit D.c Z K n w := by
  have pay := (KernelFee.bounds Z K h.rows h.rank h.words h.site h.host
    h.left h.right h.pointer).2
  rw [two_mul,Nat.add_mul] at pay
  exact pay

theorem fee_le {u v : ℕ} (ticks : ℕ) (hu : u ≤ 8*w) (hv : v ≤ w) :
    OrderFrame.fee ticks u v ≤ OrderFrame.fee ticks (8*w) w := by
  rw [OrderFrame.fee_eq,OrderFrame.fee_eq]
  gcongr

namespace Widths

variable (d : Widths r Z pc len s w)
include d

theorem side_le (o : Side) (K : ℕ) (le : f ≤ cut (data r) (width r))
    (loc : j+66 ≤ exitPC (slot Z) pc) :
    OrderSide.price (atFree (data r) f) o Z len K (width r) j ≤ side r.c Z K n s w := by
  have src := d.source (le.trans ((cut_cap r).trans (cap_limit r)))
  obtain ⟨x,y⟩ := lengths (atFree (data r) f) o d.left d.right
  apply Nat.add_le_add
  · rw [DenseFeed.setupPrice,Nat.pow_eq]
    gcongr
  · apply (sideCost_le (d.kernel o le loc) Z K).trans
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add_left x _) y) 1)

/-- The supremum ranges over all candidate cursors from zero through
the first reservation, including both endpoints. No monotonicity of a
price, guest clock or actual allocation in its argument is used. -/
theorem upper_le (o : Side) (K : ℕ) (loc : j+66 ≤ exitPC (slot Z) pc) :
    OrderPair.upper (data r) o Z len K (width r) j (cut (data r) (width r)) ≤
      side r.c Z K n s w := by
  apply Finset.sup_le
  intro i hi
  exact d.side_le o K (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) loc

end Widths

namespace Widths
variable (d : Widths r Z pc P.length s w)
include d

theorem orders (K : ℕ) :
    OrderPair.firstFee (data r) P Z K (width r) (densePC pc) ≤ side r.c Z K n s w ∧
    OrderPair.secondFee (data r) P Z K (width r) (densePC pc) ≤ side r.c Z K n s w :=
  ⟨d.side_le .forward K (free_cut r) (sites pc Z).1,
   d.upper_le .reverse K (sites pc Z).2⟩

theorem pair_le (K : ℕ) :
    (bound r P Z K (densePC pc)).cost ≤ pair r.c Z K n s w := by
  have enter := fee_le 44 d.saved (d.addr (free_limit r))
  have leave := fee_le 49 d.saved (d.addr (cap_limit r))
  obtain ⟨first,second⟩ := d.orders K
  exact Nat.add_le_add enter (Nat.add_le_add first
    (Nat.add_le_add leave (Nat.add_le_add second leave)))

theorem actual_pair {z : State} (input : DenseFeed.Input (data r) z.mem)
    (loc : z.pc = densePC pc) (K : ℕ) :
    OrderPair.price (data r) P Z K (width r) z ≤ pair r.c Z K n s w := by
  apply (OrientLink.billed input P Z K).trans
  rw [loc]
  exact d.pair_le K
end Widths

#print axioms side
#print axioms pair
#print axioms sideCost_le
#print axioms fee_le
#print axioms Widths.side_le
#print axioms Widths.upper_le
#print axioms Widths.orders
#print axioms Widths.pair_le
#print axioms Widths.actual_pair
end CVPRelease.OrientRate
