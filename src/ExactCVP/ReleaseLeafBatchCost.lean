import ExactCVP.ReleaseLeafBatchFull

/-! Polynomial time including the loop, relocated jumps and the consuming scan. -/

namespace CVPRelease.LeafBatch

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open PickRow (Bases)
open EndLeaf (Request FreshLayout FreshInput FreshExecution freshWrites freshText)
open CVPRelease.Flow (Segment Exit)

variable {d r D c : ℕ}
variable {J : Job d r D c} {m u v : Memory} {i j : ℕ} {s z : State} {P : Program}

/-- The only dependence of the per-pass radius on the batch count is
its binary length. Child-table cardinality also occurs only in bits. -/
theorem Job.radius_eq (J : Job d r D c) :
    J.R = EndLeaf.baseBits J.a J.p J.dst (J.pc+28) + (15*d+r) + J.q.nOrig^3 +
      (Nat.log 2 J.q.xs.length + 1) + J.H + J.Y + ((J.q.J+2)/3 + 1) + 1 +
        J.k.size + (15*d+r) + 12 := by
  rw [R,EndLeaf.size_eq,ScalarBounds.bits_eq_size J.k]
  rfl

theorem size_log (k : ℕ) : k.size ≤ Nat.log 2 (k+1)+1 := by
  have h := Nat.size_le_size (Nat.le_succ k)
  rw [← Scalar.bitLength_eq (k+1), Scalar.bitLength,ite_eq_right (Nat.succ_ne_zero k)] at h
  exact h

theorem Job.sizes (J : Job d r D c) :
    EndLeaf.Sizes J.R J.R (15*d+r) J.q.base.leaf.p (ScalarBounds.bits J.q.xs.length)
      J.H J.Y (ShearRAM.shearBits J.q.J) := by
  simp only [R,EndLeaf.size,EndLeaf.radius,show J.q.base.xs = J.q.xs from rfl,
    show J.q.base.J = J.q.J from rfl]
  constructor <;> omega

theorem Job.address (J : Job d r D c) :
    addressBits (max J.W.hi J.limit) ≤ EndLeaf.addressWidth J.R (15*d+r)
      J.q.base.leaf.p (ScalarBounds.bits J.q.xs.length) J.H := by
  have base : J.dst.size + J.k.size + (15*d+r) + 1 ≤ J.R ∧ J.k.size ≤ J.R ∧
      (J.site+15).size ≤ J.R ∧ 12 ≤ J.R := by
    simp only [R,EndLeaf.size,EndLeaf.radius,EndLeaf.baseBits,PickRow.baseBits,
      ScalarBounds.bits_eq_size]
    omega
  have d1 := J.sizes.dim
  have d2 := J.sizes.precision
  have limit : J.limit.size ≤ J.R+1 := by
    have pc : J.pc.size ≤ J.R := (Nat.size_le_size (by unfold site; omega :
      J.pc ≤ J.site+15)).trans base.2.2.1
    exact ScalarBounds.size_add pc ((show Nat.size 576 ≤ 12 by decide).trans base.2.2.2)
  have high : J.W.hi.size ≤ J.R+1 := by
    have stop : J.stop.size ≤ J.R := (J.ptr_bits le_rfl).trans base.1
    exact PickRow.size_max (stop.trans (Nat.le_succ _)) (PickRow.size_max
      (base.2.1.trans (Nat.le_succ _)) (PickRow.size_max
        ((Setup.size_self _).trans (by omega)) (ScalarBounds.size_add
          ((Setup.size_self _).trans d2) ((show Nat.size 2 ≤ 12 by decide).trans base.2.2.2))))
  exact (PickRow.size_max high limit).trans (by unfold EndLeaf.addressWidth; omega)

theorem Job.width (J : Job d r D c) :
    J.W.width ≤ EndLeaf.dataWidth (15*d+r) J.q.base.leaf.p (ScalarBounds.bits J.q.xs.length)
      J.H J.Y (ShearRAM.shearBits J.q.J) := by
  let n := 15*d+r
  have dim : ScalarBounds.bits n ≤ EndLeaf.productWidth n J.q.base.leaf.p J.H J.Y
      (ShearRAM.shearBits J.q.J) := by
    rw [ScalarBounds.bits_eq_size]
    have h : n ≤ n * (n+J.H+J.q.base.leaf.p+4) := Nat.le_mul_of_pos_right n (by omega)
    unfold EndLeaf.productWidth CenterBits.outputGrowth
    exact (Setup.size_self n).trans (by omega)
  change 2 * EndLeaf.productWidth n J.q.base.leaf.p J.H J.Y (ShearRAM.shearBits J.q.J) +
    ScalarBounds.bits n ≤ EndLeaf.dataWidth n _ _ _ _ _
  unfold EndLeaf.dataWidth
  omega

def unitFactor := 289 + EndLeaf.wordFactor*EndLeaf.wordFactor
def timeFactor := EndLeaf.timeFactor + 40*unitFactor
def tickFactor := EndLeaf.tickFactor + 40

theorem Job.rate_le (J : Job d r D c) : J.rate ≤ unitFactor * J.R^16 := by
  have f := J.sizes.unit_le (J.width.trans (Nat.le_add_left _ _))
  rw [rate_eq,MatVec.price_eq]
  refine le_trans ?_ f
  have := J.address
  exact Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) _)

theorem Job.account (J : Job d r D c) :
    let extra := 13 + J.k * 14 + J.loadTicks
    J.fullTicks = J.k*J.leafTicks + extra ∧
    J.fullTime = J.k*J.leafTime + extra*J.rate ∧
    extra ≤ (J.k+1) * (40*J.R^5) := by
  intro extra
  refine ⟨?_,?_,?_⟩
  · unfold fullTicks ticks roundTicks extra
    ring
  · unfold fullTime time roundTime extra
    ring
  · have pos := J.sizes.pos
    have pow : J.R ≤ J.R^5 := by simpa using Nat.pow_le_pow_right pos (by decide : 1 ≤ 5)
    have dim := J.sizes.dim
    have per : 14 + (15*d+r)*6 ≤ 40*J.R^5 := by omega
    have fixed : 19 ≤ 40*J.R^5 := by omega
    calc
      _ = J.k * (14+(15*d+r)*6) + 19 := by unfold extra loadTicks scanTicks; ring
      _ ≤ _ := by rw [Nat.add_mul J.k,one_mul]; exact Nat.add_le_add (Nat.mul_le_mul_left _ per) fixed

/-- Simultaneous powers for both text sizes. These constants do not
depend on the number of children, the count or any machine address. -/
theorem Job.polynomial (J : Job d r D c) :
    J.ticks ≤ J.fullTicks ∧ J.time ≤ J.fullTime ∧
    J.fullTicks ≤ (J.k+1) * (tickFactor * J.R^5) ∧
    J.fullTime ≤ (J.k+1) * (timeFactor * J.R^21) := by
  obtain ⟨ticks,time,extra⟩ := J.account
  refine ⟨Nat.le_add_right ..,Nat.le_add_right ..,?_,?_⟩
  · rw [ticks]
    refine (Nat.add_le_add (Nat.mul_le_mul_right _ (show J.k ≤ J.k+1 from Nat.le_succ J.k)) extra).trans ?_
    unfold leafTicks tickFactor
    rw [show Nat.pow J.R 5 = J.R^5 from rfl]
    exact le_of_eq (by ring)
  · rw [time]
    refine (Nat.add_le_add (Nat.mul_le_mul_right _ (show J.k ≤ J.k+1 from Nat.le_succ J.k))
      (Nat.mul_le_mul extra J.rate_le)).trans ?_
    unfold leafTime timeFactor
    rw [show Nat.pow J.R 21 = J.R^21 from rfl]
    exact le_of_eq (by ring)

#print axioms Job.radius_eq
#print axioms Job.rate_le
#print axioms Job.polynomial

end CVPRelease.LeafBatch
