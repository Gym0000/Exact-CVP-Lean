import ExactCVP.ReleaseDenseFeedWidth

/-!
# One price for both placements

The setup alone is quadratic in binary widths. Through GroupEntry the
linear work factor is the sum of the quota and the two list lengths plus
one. Its multiplier is the same explicit polynomial for the two orders.
-/

namespace CVPRelease.DenseFeed
open LinftySVP.Algorithm (State Program)
open GroupGate (Data)

/-- A common allowance for the auxiliary address and operand widths. -/
def allowance (w : ℕ) := 4096*(w+1)

def flat (w : ℕ) := 28 + (allowance w + 12)^2

def joinRate (w : ℕ) := 260*(w+1)*(w+1)
def buildRate (w : ℕ) := 28 + GroupBuild.rate w w
def unit (w : ℕ) := 1 + 3*allowance w + (2*allowance w + 3)^2

def preRate (w : ℕ) :=
  (joinRate w + buildRate w) + (joinRate w * unit w + buildRate w * unit w)

def armRate (w : ℕ) :=
  (9 + allowance w + 1) + (flat w*28 + (flat w*6 + (9 + allowance w + allowance w)))

def polynomial (w : ℕ) := flat w*66 + (preRate w + armRate w)

def price (d : Source m n) (L endPC : ℕ) :=
  d.factor * polynomial (d.scale L endPC)

variable {m n L endPC w : ℕ} {D : Data m n} {s : State} {P : Program}
  {d : Source m n} {o : Side}

namespace Sizes
variable (h : Sizes D s L endPC w)
include h

theorem scale : D.scale ≤ 512*(w+1) := by
  have := h.rank
  have := h.count
  have := h.other
  have := h.frontier
  have := h.quota
  unfold Data.scale
  omega

theorem join : D.joinRate ≤ joinRate w :=
  Nat.mul_le_mul (Nat.mul_le_mul_left 260 (Nat.add_le_add_right h.rank 1))
    (Nat.add_le_add_right h.count 1)

theorem build : 28 + GroupBuild.rate m n ≤ buildRate w := by
  have := h.num
  have := h.rank
  unfold buildRate GroupBuild.rate
  gcongr

theorem bucket :
    BucketJoint.price D.u n D.p D.Q (ParityRows.magnitudeWidth D.xs.get) L ≤ unit w := by
  have bound : BucketJoint.width D.u n D.p D.Q (ParityRows.magnitudeWidth D.xs.get) L ≤
      allowance w := by
    have := h.rank
    have := h.count
    have := h.frontier
    have := h.quota
    have := h.rows
    have := h.host
    have := Setup.size_self n
    unfold BucketJoint.width allowance
    omega
  unfold BucketJoint.price BucketDraw.logPrice unit
  gcongr

theorem gate : D.price (D.width s.mem) L ≤ unit w := by
  have := h.scale
  have := h.entries
  have := h.rank
  have := h.host
  have addr : D.addrWidth L ≤ allowance w := by unfold Data.addrWidth allowance; omega
  have operand : D.wordWidth (D.width s.mem) ≤ allowance w := by
    unfold Data.wordWidth allowance
    omega
  unfold Data.price unit
  exact Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) _)

theorem pre : D.jointFuel + D.jointCharge s.mem L ≤ D.factor * preRate w := by
  rw [preRate, Nat.mul_add, Data.jointCharge]
  exact Nat.add_le_add
    (D.fuel_bound.trans (Nat.mul_le_mul_left _ (Nat.add_le_add h.join h.build)))
    (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul h.join h.bucket)
      (Nat.mul_le_mul h.build h.gate)))

theorem overhead : GroupEntry.overhead D s.pc endPC ≤ armRate w := by
  have := h.scale
  have := h.rank
  have := h.divisor
  have := h.num
  have bw : GroupBoot.width D ≤ allowance w := by
    unfold GroupBoot.width Data.addrWidth GroupCredit.width allowance
    rw [Nat.size_zero]
    omega
  have aw : D.scale+2 ≤ allowance w := by unfold allowance; omega
  have boot : (s.pc+778).size ≤ allowance w := h.boot.trans (by unfold allowance; omega)
  have dest : endPC.size ≤ allowance w := h.dest.trans (by unfold allowance; omega)
  have b : GroupBoot.fee D ≤ flat w * 28 :=
    (ScheduleRAM.budget_mono (n := 28) bw).2
  have a : (ScheduleRAM.budget 6 (D.scale+2)).time ≤ flat w * 6 :=
    (ScheduleRAM.budget_mono (n := 6) aw).2
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left boot 9) 1)
    (Nat.add_le_add b (Nat.add_le_add a (Nat.add_le_add (Nat.add_le_add_left dest 9) aw)))

end Sizes

theorem price_bound {u : LinftySVP.Algorithm.Memory} (r : Ready d o u s.mem)
    (site : Guest.Placed P s.pc (GroupEntry.program endPC s.pc)) :
    setupPrice d + (GroupEntry.pre (d.gate o) P s + GroupEntry.overhead (d.gate o) s.pc endPC) ≤
      price d P.length endPC := by
  have h := r.sizes site
  have pre := h.pre
  rw [Source.factor_eq] at pre
  have pos : 0 < d.factor := Nat.succ_pos _
  have b : d.width ≤ allowance (d.scale P.length endPC) := by
    unfold allowance Source.scale
    omega
  have flatCost : setupPrice d ≤ flat (d.scale P.length endPC)*66 :=
    (ScheduleRAM.budget_mono (n := 66) b).2
  rw [price, polynomial, Nat.mul_add, Nat.mul_add d.factor (preRate _)]
  exact Nat.add_le_add (flatCost.trans (Nat.le_mul_of_pos_left _ pos))
    (Nat.add_le_add pre (h.overhead.trans (Nat.le_mul_of_pos_left _ pos)))

#print axioms polynomial
#print axioms price_bound
end CVPRelease.DenseFeed
