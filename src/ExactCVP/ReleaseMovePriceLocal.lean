import ExactCVP.ReleaseMovePriceBounds

/-! # Initialization, register transfers and local returns -/

namespace CVPRelease.MovePrice

open Spec (Basis)
open MatVec (Mat)
open LinftySVP.Algorithm (bits)
open CVP.Parameters (Cost HasRate)
open InputBounds (W W_rate)
open LinkRate (const_rate scale_rate mul_zero_rate rank_rate length_rate)
open SvcRate (pow_rate)
open IssuedClip (askPC stopPC)

variable {m n h u L P o : ℕ} {B : Basis m n} {M : Mat m n} {e : ℤ}
  {F G K : Cost}

/-- Common width of the data addresses up through the end of the guest bank. -/
def bankBits (F : Cost) : Cost := fun n L => F n L + incrementBudget n L + 1

theorem bankBits_rate (hf : HasRate F 0) : HasRate (bankBits F) 0 :=
  (hf.add incrementBudget_rate).add (const_rate 1)

theorem Bounds.limit_size (b : Bounds B M e h u L) (hp : P.size ≤ F n L) :
    (MoveOne.limit P h B).size ≤ bankBits F n L :=
  (Nat.size_le_size (b.limit_le P)).trans (size_add_le hp)

theorem Bounds.bank_size (b : Bounds B M e h u L) (hp : P.size ≤ F n L) :
    (MoveOne.p P m n h).size ≤ bankBits F n L :=
  (Nat.size_le_size (b.bank_le P)).trans (size_add_le hp)

/-- The charge of a fixed instruction sequence with bounded address and data widths. -/
def blockPrice (a w k : ℕ) := (1 + 3*a + (w+a+3)^2) * k

theorem blockPrice_rate (hf : HasRate F 0) (hg : HasRate G 0) (hk : HasRate K 0) :
    HasRate (fun n L => blockPrice (F n L) (G n L) (K n L)) 0 :=
  mul_zero_rate (((const_rate 1).add (scale_rate 3 hf)).add
    (pow_rate ((hg.add hf).add (const_rate 3)) 2)) hk

theorem charge_le {p pc w a d : ℕ} (high : p.size ≤ a) (data : w ≤ d) (k : ℕ) :
    QueryRAM.charge p pc w k ≤ blockPrice (a + pc.size) d k := by
  have addr : (max p pc).size ≤ a + pc.size :=
    ClipRAM.max_width (high.trans (Nat.le_add_right ..)) (Nat.le_add_left ..)
  rw [QueryRAM.charge, DenomRAM.addrLen_eq, blockPrice]
  change (1 + 3*(max p pc).size + (w+(max p pc).size+3)^2)*k ≤ _
  gcongr

def initBudget (F : Cost) (pc : ℕ) : Cost := fun n L =>
  MoveInit.timePoly (F n L) n (W L) pc.size n (W L)

theorem drawTickPoly_rate :
    HasRate (fun n L => MoveInit.drawTickPoly n (W L)) 0 := by
  have stride := mul_zero_rate rank_rate (W_rate.add (const_rate 17))
  have read := (scale_rate 8 (((scale_rate 4 W_rate).add (const_rate 17)).add stride)).add
    (const_rate 8)
  have matrix := (mul_zero_rate (scale_rate 24 rank_rate) rank_rate).add (scale_rate 22 rank_rate)
  exact read.add (((matrix.add (scale_rate 16 stride)).add (scale_rate 85 W_rate)).add
    (const_rate 910))

theorem initBudget_rate (hf : HasRate F 0) (pc : ℕ) : HasRate (initBudget F pc) 0 := by
  have addr := (((hf.add (scale_rate 2 rank_rate)).add W_rate).add (const_rate pc.size)).add
    (const_rate 12)
  have data := ((mul_zero_rate rank_rate (W_rate.add (const_rate 17))).add
    (scale_rate 3 (W_rate.add (const_rate 17)))).add (const_rate 2)
  have init := mul_zero_rate (((const_rate 1).add (scale_rate 3 addr)).add
    (pow_rate (addr.add (const_rate 3)) 2)) ((scale_rate 7 W_rate).add (const_rate 19))
  exact init.add (blockPrice_rate addr data drawTickPoly_rate)

theorem Bounds.init_le (b : Bounds B M e h u L) (hp : P.size ≤ F n L) (pc : ℕ) :
    MoveInit.totalCost P n h pc ≤ initBudget F pc n L := by
  refine (MoveInit.totalCost_le ..).trans ?_
  have hn := size_le_self n
  have hh := b.height
  have hs := (size_le_self h).trans hh
  simp only [initBudget, MoveInit.timePoly, MoveInit.initTimePoly, MoveInit.addressPoly,
    MoveInit.drawTickPoly, Nat.pow_eq]
  gcongr

/-- The two transfers have the same operands and different fixed lengths. -/
def transferBudget (F : Cost) (endPC ticks : ℕ) : Cost := fun n L =>
  blockPrice (bankBits F n L + endPC.size) (L + W L) ticks

theorem transferBudget_rate (hf : HasRate F 0) (endPC ticks : ℕ) :
    HasRate (transferBudget F endPC ticks) 0 :=
  blockPrice_rate ((bankBits_rate hf).add (const_rate endPC.size)) (length_rate.add W_rate)
    (const_rate ticks)

theorem Bounds.transfer_width (b : Bounds B M e h u L) : bits e + u.size ≤ L + W L :=
  Nat.add_le_add b.den ((size_le_self u).trans b.radius)

theorem Bounds.fee_le (b : Bounds B M e h u L) (hp : P.size ≤ F n L) (pc : ℕ) :
    MoveOne.fee P m n h u e (pc+336) ≤ transferBudget F (pc+355) 19 n L :=
  charge_le (pc := pc+355) (b.bank_size hp) b.transfer_width 19

def resetBudget (F : Cost) (pc : ℕ) : Cost := transferBudget F (pc+13) 13

theorem resetBudget_rate (hf : HasRate F 0) (pc : ℕ) : HasRate (resetBudget F pc) 0 :=
  transferBudget_rate hf _ _

theorem Bounds.resetCost_le (b : Bounds B M e h u L) (hp : P.size ≤ F n L) (pc : ℕ) :
    MoveOne.resetCost P h u e B pc ≤ resetBudget F pc n L :=
  charge_le (pc := pc+13) (b.limit_size hp) b.transfer_width 13

/-- The local branch can write a zero row even at an unrelated output base. -/
def skipBudget (F : Cost) (pc sz : ℕ) : Cost := fun n L =>
  (9 + (askPC pc).size) +
    (blockPrice (F n L + n + 1 + (pc+21).size) 0 (IssuedClip.localTicks n false) +
      (9 + (stopPC pc sz).size + F n L))

theorem skipBudget_rate (hf : HasRate F 0) (pc sz : ℕ) :
    HasRate (skipBudget F pc sz) 0 := by
  have tick : HasRate (fun n _ => IssuedClip.localTicks n false) 0 :=
    (const_rate 4).add ((const_rate 3).add ((const_rate 4).add
      ((mul_zero_rate rank_rate (const_rate 6)).add (const_rate 3))))
  have addr := ((hf.add rank_rate).add (const_rate 1)).add (const_rate (pc+21).size)
  exact (const_rate (9 + (askPC pc).size)).add ((blockPrice_rate addr (const_rate 0) tick).add
    ((const_rate (9 + (stopPC pc sz).size)).add hf))

theorem skipPrice_le (ho : o.size ≤ F n L) (pc sz : ℕ) (active : Bool) :
    IssuedClip.skipPrice pc sz o n active ≤ skipBudget F pc sz n L :=
  (IssuedClip.skip_bound ..).trans (Nat.add_le_add_left
    (Nat.add_le_add (charge_le (pc := pc+21) (size_add_le (b := n) ho) le_rfl _)
      (Nat.add_le_add_left ho _)) _)

#print axioms bankBits_rate
#print axioms Bounds.limit_size
#print axioms Bounds.bank_size
#print axioms blockPrice_rate
#print axioms charge_le
#print axioms drawTickPoly_rate
#print axioms initBudget_rate
#print axioms Bounds.init_le
#print axioms transferBudget_rate
#print axioms Bounds.transfer_width
#print axioms Bounds.fee_le
#print axioms resetBudget_rate
#print axioms Bounds.resetCost_le
#print axioms skipBudget_rate
#print axioms skipPrice_le

end CVPRelease.MovePrice
