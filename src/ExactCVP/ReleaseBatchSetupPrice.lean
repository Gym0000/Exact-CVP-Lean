import ExactCVP.ReleaseBatchSetupPlaced

/-! Explicit bounds on the window and the charged cost. The unbounded start
address and host PC occur in the time polynomial only through bit lengths. -/
namespace CVPRelease.BatchSetup

open LinftySVP.Algorithm (bits addressBits)
open QueryRAM (wordPoly wirePoly capacity)
open Issued (lengthPoly)

variable {free pc m r n b B l : ℕ}

/-- Extra words after the clean base, allowing for the maximum wire reservation,
both quadratic decoder buffers and the pointer published in 52. -/
def spacePoly (m r n B : ℕ) :=
  let c := lengthPoly m r B
  m + r + k n + (r+k n)*r + QueryRAM.count m r + c + 2 + c*c + c*c + r

def addressPoly (A I m r n B : ℕ) := A + I + spacePoly m r n B + 185

def widthPoly (A I m r n B : ℕ) :=
  wordPoly m r B + addressPoly A I m r n B + 2

def tickPoly (m r B : ℕ) :=
  7 + (5 + (r*r*10+3)) + 9 + (wirePoly m r B + 12) + 13

def timePoly (A I m r n B : ℕ) :=
  let addr := addressPoly A I m r n B
  let width := widthPoly A I m r n B
  (1 + 3*addr + (width+1)^2) * tickPoly m r B

/-- Price at the fixed return PC using the common physical window. -/
def price (free pc m r n b l : ℕ) :=
  let W := window free m r n b l
  QueryRAM.charge W.hi (pc+183) W.width (ticks m r b)

theorem ticks_le_price : ticks m r b ≤ price free pc m r n b l :=
  Issued.charge_ge ..

theorem tick_bound (hb : b ≤ B) : ticks m r b ≤ tickPoly m r B := by
  have hw : QueryRAM.wireTicks m r b ≤ wirePoly m r B := by
    apply (QueryRAM.wire_poly ..).trans
    unfold wirePoly QueryRAM.tickPoly wordPoly
    gcongr
  unfold ticks prepareTicks ShortestRAM.unitsTicks tickPoly
  omega

theorem capacity_bound (hb : b ≤ B) : capacity m r b ≤ lengthPoly m r B := by
  apply (QueryRAM.capacity_poly ..).trans
  unfold lengthPoly wordPoly
  gcongr

theorem window_bound (hb : b ≤ B) (fit : 1 + l ≤ capacity m r b) :
    (window free m r n b l).hi + r ≤ free + spacePoly m r n B := by
  have bound : capacity m r b ≤ lengthPoly m r B := capacity_bound hb
  have len : l ≤ lengthPoly m r B := by omega
  have sq := Nat.mul_le_mul len len
  change max (p free m r n + capacity m r b) (F free m r n l) + r ≤ _
  simp only [F, Issued.frontier, Issued.dst, Issued.out, ShortBits.cap, p, fields, a,
    score, spacePoly]
  omega

theorem size_add (i j : ℕ) : (i+j).size ≤ i.size + j + 1 := by
  have small : j.size ≤ j := Nat.size_le.mpr Nat.lt_two_pow_self
  have h : bits ((i : ℤ)+j) ≤ i.size+j+1 :=
    LinftySVP.Algorithm.bits_add_bound _ _ (Nat.le_add_right ..)
      (small.trans (Nat.le_add_left ..))
  rw [← Nat.cast_add] at h
  exact h

theorem address_bound (free pc m r n B : ℕ) :
    addressBits (max (free + spacePoly m r n B) (pc+183)) ≤
      addressPoly free.size pc.size m r n B := by
  have lo := size_add free (spacePoly m r n B)
  have hi := size_add pc 183
  change Nat.size (max _ _) ≤ _
  unfold addressPoly
  rw [max_def]
  split <;> omega

theorem addr_le (hb : b ≤ B) (fit : 1 + l ≤ capacity m r b) :
    addressBits (max (window free m r n b l).hi (pc+183)) ≤
      addressPoly free.size pc.size m r n B :=
  (Nat.size_le_size (max_le_max_right _ ((Nat.le_add_right ..).trans
    (window_bound hb fit)))).trans (address_bound ..)

theorem width_le (hb : b ≤ B) :
    (window free m r n b l).width ≤ wordPoly m r B := by
  change max (QueryRAM.width m r b) (bits 0) ≤ _
  refine max_le ((QueryRAM.width_poly ..).trans ?_) (Nat.zero_le _)
  unfold wordPoly
  gcongr

theorem env_le (hb : b ≤ B) (fit : 1 + l ≤ capacity m r b) :
    ((window free m r n b l).env (pc+183)).width ≤
      widthPoly free.size pc.size m r n B :=
  Nat.add_le_add_right (Nat.add_le_add (width_le hb) (addr_le hb fit)) _

theorem price_bound (hb : b ≤ B) (fit : 1 + l ≤ capacity m r b) :
    price free pc m r n b l ≤ timePoly free.size pc.size m r n B := by
  have addr := addr_le (free := free) (pc := pc) (n := n) hb fit
  have width := width_le (free := free) (n := n) (l := l) (m := m) (r := r) hb
  have hz := tick_bound (m := m) (r := r) hb
  simp only [price, QueryRAM.charge, DenomRAM.addrLen_eq, timePoly, widthPoly,
    Nat.add_assoc]
  gcongr

#print axioms price
#print axioms timePoly
#print axioms window_bound
#print axioms addr_le
#print axioms env_le
#print axioms price_bound

end CVPRelease.BatchSetup
