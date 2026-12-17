import ExactCVP.ReleaseKernelFeeCost
import ExactCVP.ReleaseKernelFeeRate

/-! # Scalar-only price estimates and rates for arbitrary families of old states -/

namespace CVPRelease.KernelFee

open CVP.Parameters (Schedule Cost HasRate Fits gamma)
open LinftySVP.Algorithm (Program State)
open GroupGate (Data Input)
open GroupKernel (growth price finish funds)

variable {m n w b K : ℕ} {D : Data m n} {P : Program} {s : State}

/-- For a numerical price, it suffices to bound the two actual maxima
used by the join. No layout, register, cleanliness, or positivity
precondition is needed on the old state or the list lengths. -/
theorem pre_raw (d : Sizes D w s.pc P.length b) (mem : D.width s.mem ≤ b)
    (parity : ParityRows.magnitudeWidth D.xs.get ≤ b) :
    GroupEntry.pre D P s ≤ 2 * D.factor * JoinEnvelope.unitCost b := by
  have step : D.joinRate + (28 + GroupBuild.rate m n) ≤ JoinEnvelope.steps b :=
    Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ d.rank))
      (Nat.succ_le_succ d.left)) (Nat.add_le_add_left (JoinEnvelope.rate_mono d.rows d.rank) _)
  have bit :
      BucketJoint.width D.u n D.p D.Q (ParityRows.magnitudeWidth D.xs.get) P.length ≤
        JoinEnvelope.binary b ∧ D.wordWidth (D.width s.mem) ≤ JoinEnvelope.binary b ∧
      D.addrWidth P.length ≤ JoinEnvelope.binary b := by
    have := quota_bits D
    have := size_self n
    have := d.rank
    have := d.pointer
    have := d.left
    have := d.right
    have := d.host
    unfold BucketJoint.width Data.wordWidth Data.addrWidth Data.scale JoinEnvelope.binary
    omega
  obtain ⟨x,word,addr⟩ := bit
  have raw : D.polynomial s.mem P.length ≤ JoinEnvelope.unitCost b := by
    refine le_trans ?_ (Nat.le_add_right ..)
    refine le_trans ?_ (Nat.mul_le_mul_right _ step)
    rw [Nat.add_mul]
    apply Nat.add_le_add
    · simp only [BucketJoint.price,BucketDraw.logPrice,Nat.pow_eq]
      gcongr
    · apply Nat.mul_le_mul_left
      unfold Data.price
      exact Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) _)
  rw [two_mul,Nat.add_mul]
  exact Nat.add_le_add (D.fuel_bound.trans (Nat.mul_le_mul_left _
    (step.trans (JoinEnvelope.steps_unit b)))) (Nat.mul_le_mul_left _ raw)

theorem price_le_raw (d : Sizes D w s.pc P.length b) (mem : D.width s.mem ≤ b)
    (parity : ParityRows.magnitudeWidth D.xs.get ≤ b) (Z : Program) (K : ℕ) :
    price D P Z s K w ≤ D.factor * Unit D.c Z K n b := by
  have h := widths d Z
  have pos : 0 < D.factor := Nat.succ_pos _
  have entryCost := (entry_le h).trans (Nat.le_mul_of_pos_left _ pos)
  have pre := (pre_raw d mem parity).trans
    (Nat.mul_le_mul_left _ (unitCost_mono (show b ≤ 7*b by omega)))
  simp only [Unit]
  rw [Nat.mul_add D.factor, Nat.mul_add D.factor, ← Nat.mul_assoc D.factor 2,
    Nat.mul_comm D.factor 2]
  exact Nat.add_le_add (Nat.add_le_add pre entryCost) (reserve_le h K)

section Families

variable {M N W S B : Cost} {c : Schedule} {ρ δ r : ℝ}

/-- Even the schedules of these allocations may vary with the input. -/
theorem growth_size_rate (hn : HasRate N 0) (hb : HasRate B 0)
    (data : ∀ i j, Data (M i j) (N i j))
    (sizes : ∀ i j, GrowthSizes (data i j) (W i j) (B i j)) :
    HasRate (fun i j => (growth (data i j) (W i j)).size) 0 :=
  (G_size_rate_of_rank hn hb).mono fun i j => Nat.size_le_size (growth_le (sizes i j))

variable {data : ∀ n L, Data (M n L) n} {host : ℕ → ℕ → Program} {old : ℕ → ℕ → State}

/-- A rate for the actual price, including both maxima evaluated in the
original state. Neither the state nor the host text needs a rate. -/
theorem price_rate (fit : Fits c ρ δ) (Z : Program) (K : ℕ)
    (hb : HasRate B 0) (hs : HasRate S r) (le : r ≤ 1 - gamma c)
    (sched : ∀ n L, (data n L).c = c)
    (sizes : ∀ n L, Sizes (data n L) (W n L) (old n L).pc (host n L).length (B n L))
    (left : ∀ n L, (data n L).u ≤ S n L) (right : ∀ n L, (data n L).v ≤ S n L)
    (mem : ∀ n L, (data n L).width (old n L).mem ≤ B n L)
    (parity : ∀ n L, ParityRows.magnitudeWidth (data n L).xs.get ≤ B n L) :
    HasRate (fun n L => price (data n L) (host n L) Z (old n L) K (W n L)) (1 - gamma c) := by
  refine (fee_rate fit Z K hb hs le).mono fun n L => ?_
  have localCost := price_le_raw (sizes n L) (mem n L) (parity n L) Z K
  rw [sched n L] at localCost
  exact localCost.trans (Nat.mul_le_mul_right _
    (JoinEnvelope.factor_le (sched n L) (left n L) (right n L)))

/-- A rate for the caller's sum itself, with no entry or data hypotheses. -/
theorem sum_rate (fit : Fits c ρ δ) (Z : Program) (K : ℕ)
    (hb : HasRate B 0) (hs : HasRate S r) (le : r ≤ 1 - gamma c)
    (pc len : Cost) (sched : ∀ n L, (data n L).c = c)
    (sizes : ∀ n L, Sizes (data n L) (W n L) (pc n L) (len n L) (B n L))
    (left : ∀ n L, (data n L).u ≤ S n L) (right : ∀ n L, (data n L).v ≤ S n L) :
    HasRate (fun n L =>
      let D := data n L
      2*(D.Q+D.u+D.v+1) * JoinEnvelope.unitCost
          (M n L+n+D.p.size+D.u.size+D.v.size+(len n L).size+W n L) +
        GroupEntry.overhead D (pc n L) (finish (pc n L) Z) +
        GroupEngine.reserve D (funds D Z K (W n L) (pc n L))) (1 - gamma c) := by
  refine (fee_rate fit Z K hb hs le).mono fun n L => ?_
  have localCost := sum_le (sizes n L) Z K
  rw [sched n L] at localCost
  exact localCost.trans (Nat.mul_le_mul_right _
    (JoinEnvelope.factor_le (sched n L) (left n L) (right n L)))

end Families

#print axioms pre_raw
#print axioms price_le_raw
#print axioms growth_size_rate
#print axioms price_rate
#print axioms sum_rate

end CVPRelease.KernelFee
