import ExactCVP.ReleaseTrialStockResident

/-! # One binary width allowance, independent even of the schedule -/

namespace CVPRelease.TrialStock

open LinftySVP.Algorithm (Memory State Program)
open RSA.RAM.Lib (WordsAt)
open CVP.Parameters (Schedule Cost Fits HasRate cold hot labels)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open Edge (TableAt RowAt)
open TrialTable (coldPairs hotPairs copies total)
open GridSwitch (upperBase next)

variable {m n F X : ℕ} {A B : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {us : List (Coeff n)} {c : Schedule} {s : State} {u v : Memory}

open LinkRate (scale_rate rank_rate length_rate const_rate)
open InputBounds (W W_rate)
open GramRebase (stageWidth stage_rate)

/-- Bound the logarithm of the additional movement allocation with
hot depth at most n. This avoids a rate hypothesis on a guest or a
schedule when bounding addresses. -/
def growth (n L : ℕ) := W L + (132*n+1) + MovePrice.incrementBudget n L

theorem growth_rate : HasRate growth 0 :=
  (W_rate.add ((scale_rate 132 rank_rate).add (const_rate 1))).add MovePrice.incrementBudget_rate

theorem growth_le (c : Schedule) (n L : ℕ) : (MovePrice.extra c n L).size ≤ growth n L := by
  have small (k : ℕ) : k.size ≤ k := Nat.size_le.mpr Nat.lt_two_pow_self
  have a := TurnTable.prod_size (W L) (2^(132 * hot c n))
  rw [Nat.size_pow] at a
  apply (TurnTable.prod_size (MovePrice.countBudget c n L) (MovePrice.incrementBudget n L)).trans
  apply Nat.add_le_add _ (small _)
  unfold MovePrice.countBudget
  have := (GridArgs.nested c n).2.2
  have := small (W L)
  omega

def address (n L : ℕ) :=
  5 * (MoveLimits.addr n L + growth n L + 1 + MoveLimits.digits n L + L + 2*n + 5 +
    4*FilterWidths.count n L + 66) + n + 9 + 8

theorem address_rate : HasRate address 0 := by
  have a := ((MoveLimits.addr_rate.add growth_rate).add (const_rate 1)).add MoveLimits.digits_rate
  have b := ((a.add length_rate).add (scale_rate 2 rank_rate)).add (const_rate 5)
  have d := (b.add (scale_rate 4 FilterWidths.count_rate)).add (const_rate 66)
  exact (((scale_rate 5 d).add rank_rate).add (const_rate 9)).add (const_rate 8)

theorem address_le (c : Schedule) (n L : ℕ) : TrialTable.pointers c n L ≤ address n L := by
  unfold TrialTable.pointers TrialTable.width FilterPrice.pointers AfterStream.limit StreamCharge.cap
    MovePrice.grownBits address
  have := growth_le c n L
  omega

/-- Original n,L only. All summands are widths or polynomial bounds
on widths. In particular the draw count itself is never a summand. -/
def width (n L : ℕ) :=
  address n L + 2*W L + MoveLimits.upper n L + 32*(n+6) + stageWidth L

theorem width_rate : HasRate width 0 :=
  ((((address_rate.add (scale_rate 2 W_rate)).add MoveLimits.upper_rate).add
    (scale_rate 32 (rank_rate.add (const_rate 6)))).add stage_rate)

structure Room (n L w : ℕ) : Prop where
  ptr : address n L ≤ w
  wire : 2 * W L ≤ w
  level : MoveLimits.upper n L ≤ w
  small : 32*(n+6) ≤ w
  stage : stageWidth L ≤ w

theorem room (n L : ℕ) : Room n L (width n L) := by
  unfold width
  constructor <;> omega

theorem Stock.frontier (h : Stock c A t x us F v) :
    F.size ≤ width n (cvpBits A t).length :=
  h.bound.trans ((address_le ..).trans (room ..).ptr)

theorem Stock.wire (h : Stock c A t x us F v) :
    (cvpBits (replay A x n).basis t).length ≤ W (cvpBits A t).length :=
  let input := InputBounds.input h.full t
  (input.targets (input.state x n)).direct.length

#print axioms growth_le
#print axioms address_rate
#print axioms address_le
#print axioms width_rate
#print axioms Stock.frontier
#print axioms Stock.wire

end CVPRelease.TrialStock
