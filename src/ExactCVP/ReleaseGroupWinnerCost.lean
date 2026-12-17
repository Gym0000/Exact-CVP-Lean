import ExactCVP.ReleaseGroupWinnerRun

/-! # A uniform fee across a group traversal -/

namespace CVPRelease.GroupWinner

open CVP.Parameters (Schedule)
open LinftySVP.Layered.Main (Window)
open ScoreFold (Reply Row)

variable {m n w F L v g : ℕ} {c : Schedule} {old : Reply n} {z : Row n}

/-- Width at a placement whose exclusive code endpoint is at most L. -/
def wordBound (c : Schedule) (F L w m n v g : ℕ) :=
  4*w + 2*n.size + m.size + c.h.size + v.size + g.size + (max F L).size + 5

def price (c : Schedule) (F L w m n v g : ℕ) :=
  1 + 3*(max F L).size + (wordBound c F L w m n v g + 1)^2

/-- Pay the extra tick of an empty incumbent uniformly. The total
group count g equals the sum of the index and the remaining count. -/
def fee (c : Schedule) (F L w m n v g : ℕ) :=
  price c F L w m n v g * (m * (10*n + 17) + 32)

theorem env_width :
    ((window c F w m n v g).env L).width = wordBound c F L w m n v g := by
  change ScoreRAM.scoreWidth w m n + 1 + controlWidth c v g + (max F L).size + 2 = _
  unfold ScoreRAM.scoreWidth ScoreRAM.dotWidth controlWidth wordBound
  omega

theorem unit_price :
    (window c F w m n v g).unit L = price c F L w m n v g := by
  rw [Window.unit, env_width]
  rfl

theorem charge_le :
    price c F L w m n v g * ticks m old z ≤ fee c F L w m n v g :=
  Nat.mul_le_mul_left _ (ticks_le ..)

theorem ticks_fee : ticks m old z ≤ fee c F L w m n v g :=
  (Nat.le_mul_of_pos_left _ (show 0 < price c F L w m n v g by
    unfold price
    omega)).trans charge_le

/-- A single precomputed bound can cover frontiers and widths that
increase during the enclosing loop. -/
theorem fee_mono {G K w' v' g' : ℕ} (mem : F ≤ G) (pc : L ≤ K) (width : w ≤ w')
    (count : v ≤ v') (groups : g ≤ g') :
    fee c F L w m n v g ≤ fee c G K w' m n v' g' := by
  have addr := Nat.size_le_size (max_le_max mem pc)
  have words : wordBound c F L w m n v g ≤ wordBound c G K w' m n v' g' := by
    have := Nat.size_le_size groups
    have := Nat.size_le_size count
    unfold wordBound
    omega
  unfold fee price
  gcongr

/-- Explicit degree-four bound in dimensions, magnitude width and
binary lengths. No value of an overwritten register occurs. -/
theorem fee_polynomial (c : Schedule) (F L w m n v g : ℕ) :
    fee c F L w m n v g ≤
      640 * (m + n + w + c.h.size + v.size + g.size + (max F L).size + 2)^4 := by
  let S := m + n + w + c.h.size + v.size + g.size + (max F L).size + 2
  have two : 2 ≤ S := by unfold S; omega
  have addr : (max F L).size ≤ S := by unfold S; omega
  have width : wordBound c F L w m n v g + 1 ≤ 4*S := by
    have : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
    have : m.size ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
    unfold wordBound S
    omega
  have unit : price c F L w m n v g ≤ 20*S^2 := by
    calc
      _ ≤ 1 + 3*S + (4*S)^2 := by unfold price; gcongr
      _ ≤ _ := by nlinarith
  have count : m*(10*n+17)+32 ≤ 32*S^2 := by
    have hm : m ≤ S := by unfold S; omega
    have hn : n ≤ S := by unfold S; omega
    calc
      _ ≤ S*(10*S+17)+32 := by gcongr
      _ ≤ _ := by nlinarith
  exact (Nat.mul_le_mul unit count).trans_eq (show 20*S^2 * (32*S^2) = 640*S^4 by ring)

#print axioms env_width
#print axioms unit_price
#print axioms charge_le
#print axioms ticks_fee
#print axioms fee_mono
#print axioms fee_polynomial

end CVPRelease.GroupWinner
