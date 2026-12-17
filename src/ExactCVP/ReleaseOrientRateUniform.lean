import ExactCVP.ReleaseOrientRateCost

/-! # Uniform functions of the original rank and input length -/
namespace CVPRelease.OrientRate

open CVP.Parameters (Schedule Cost HasRate Fits gamma hot)
open LinftySVP.Algorithm (Program)
open OrientFork (Request)
open JoinEnvelope (warmSize)
open LinkRate (const_rate scale_rate mul_zero_rate succ_rate)
open SvcRate (pow_rate)

variable {c : Schedule} {ρ δ e : ℝ} {B A S W : Cost}

theorem scan_rate (hw : HasRate W 0) : HasRate (fun n L => scan (W n L)) 0 := by
  have b := scale_rate 8 hw
  have addr := (b.add (scale_rate 2 hw)).add (const_rate 4)
  have word := ((scale_rate 11 b).add (scale_rate 3 hw)).add (const_rate 32)
  have price := ((const_rate 1).add (scale_rate 3 addr)).add (pow_rate word 2)
  have dim := hw.add (const_rate 1)
  have steps := ((scale_rate 5 hw).add (const_rate 41)).add (mul_zero_rate (scale_rate 64 dim) dim)
  exact mul_zero_rate price steps

theorem close_rate (hw : HasRate W 0) : HasRate (fun n L => close (W n L)) 0 := by
  have sideBits := hw.add (const_rate 2)
  have word := (((scale_rate 11 hw).add (scale_rate 4 sideBits)).add hw).add (const_rate 6)
  have price := ((const_rate 1).add (scale_rate 3 hw)).add (pow_rate word 2)
  have dim := hw.add (const_rate 1)
  exact mul_zero_rate price ((scale_rate 34 (mul_zero_rate dim dim)).add (const_rate 38))

theorem frame_rate (k : ℕ) (hw : HasRate W 0) :
    HasRate (fun n L => OrderFrame.fee k (8*W n L) (W n L)) 0 := by
  have word := (((scale_rate 8 hw).add hw).add hw).add (const_rate 3)
  exact mul_zero_rate (((const_rate 1).add (scale_rate 3 hw)).add (pow_rate word 2)) (const_rate k)

theorem side_rate (fit : Fits c ρ δ) (Z : Program) (K : ℕ) (hw : HasRate W 0)
    (hs : HasRate S e) (le : e ≤ 1 - gamma c) :
    HasRate (fun n L => side c Z K n (S n L) (W n L)) (1 - gamma c) := by
  have nonneg : 0 ≤ 1 - gamma c := by linarith only [fit.gamma_bounds.2]
  have setup := mul_zero_rate ((const_rate 28).add
    (pow_rate ((scale_rate 8 hw).add (const_rate 12)) 2)) (const_rate 66)
  have unit := (KernelFee.uniform c Z K hw).1
  exact (setup.raise nonneg).add (mul_zero_rate (JoinEnvelope.factor_rate fit hs le) unit)

theorem pair_rate (fit : Fits c ρ δ) (Z : Program) (K : ℕ) (hw : HasRate W 0)
    (hs : HasRate S e) (le : e ≤ 1 - gamma c) :
    HasRate (fun n L => pair c Z K n (S n L) (W n L)) (1 - gamma c) := by
  have nonneg : 0 ≤ 1 - gamma c := by linarith only [fit.gamma_bounds.2]
  have step := side_rate fit Z K hw hs le
  have publish := (frame_rate 49 hw).raise nonneg
  exact ((frame_rate 44 hw).raise nonneg).add (step.add (publish.add (step.add publish)))

theorem bill_rate (fit : Fits c ρ δ) (Z : Program) (K : ℕ) (hw : HasRate W 0)
    (hs : HasRate S e) (le : e ≤ 1 - gamma c) :
    HasRate (fun n L => bill c Z K n (S n L) (W n L)) (1 - gamma c) := by
  have nonneg : 0 ≤ 1 - gamma c := by linarith only [fit.gamma_bounds.2]
  have cut : HasRate (fun n _ => Nat.pow 2 (n-hot c n)) (1 - gamma c) :=
    (JoinEnvelope.limit_rate fit).mono fun _ _ => Nat.le_mul_of_pos_left _ (by decide : 0 < 512)
  have sparse := mul_zero_rate (succ_rate nonneg cut) (scan_rate hw)
  exact sparse.add (((scan_rate hw).raise nonneg).add
    ((pair_rate fit Z K hw hs le).add ((close_rate hw).raise nonneg)))

/-- Both inputs are bounds on bit lengths, except that B also covers m.
Only B affects the reservation. -/
def fee (c : Schedule) (Z : Program) (K : ℕ) (B A : Cost) : Cost := fun n L =>
  let s := warmSize c n L
  bill c Z K n s (clockWidth c Z n (B n L) s (A n L))

theorem fee_rate (fit : Fits c ρ δ) (Z : Program) (K : ℕ) (hb : HasRate B 0)
    (ha : HasRate A 0) : HasRate (fee c Z K B A) (1 - gamma c) :=
  bill_rate fit Z K (clockWidth_rate c Z hb (JoinEnvelope.warmSize_rate fit) ha)
    (JoinEnvelope.warmSize_rate fit) le_rfl

variable {m n L pc : ℕ} {r : Request m n} {P : Program}

theorem price_le (Z : Program) (K : ℕ) (eq : r.c = c)
    (d : Sizes r pc P.length (B n L) (warmSize c n L) (A n L)) :
    OrientLink.price r P Z K pc ≤ fee c Z K B A n L := by
  subst c
  exact (bounds Z K d).2

/-- All sizes, placements and requests come after the two uniform caps.
The lengths may vanish and no orientation is assumed successful. -/
theorem uniform (fit : Fits c ρ δ) (Z : Program) (K : ℕ)
    (hb : HasRate B 0) (ha : HasRate A 0) :
    HasRate (fee c Z K B A) (1 - gamma c) ∧
    HasRate (fun n L => (G c B n L).size) 0 ∧
    ∀ n L m (r : Request m n) (P : Program) (pc : ℕ),
      r.c = c → m ≤ B n L → (Spec.cvpBits r.B r.t).length ≤ B n L → r.inputBits ≤ B n L →
      r.u ≤ warmSize c n L → r.v ≤ warmSize c n L →
      pc.size ≤ A n L → P.length.size ≤ A n L → r.F.size ≤ A n L →
      OrientLink.price r P Z K pc ≤ fee c Z K B A n L ∧ OrientLink.limit r ≤ r.F + G c B n L := by
  refine ⟨fee_rate fit Z K hb ha,G_size_rate fit hb,?_⟩
  intro n L m r P pc eq hm wire digits left right site host ptr
  have h : Sizes r pc P.length (B n L) (warmSize c n L) (A n L) :=
    ⟨⟨hm,wire,digits,left,right⟩,site,host,ptr⟩
  exact ⟨price_le Z K eq h,h.toInputs.space⟩

/-- The hosts, entry addresses, rational data and lists can all vary
with the two indices. -/
theorem price_rate {M : Cost} (fit : Fits c ρ δ) (Z : Program) (K : ℕ)
    (hb : HasRate B 0) (ha : HasRate A 0) (req : ∀ n L, Request (M n L) n)
    (host : ℕ → ℕ → Program) (site : Cost)
    (sched : ∀ n L, (req n L).c = c)
    (sizes : ∀ n L, Sizes (req n L) (site n L) (host n L).length
      (B n L) (warmSize c n L) (A n L)) :
    HasRate (fun n L => OrientLink.price (req n L) (host n L) Z K (site n L)) (1-gamma c) :=
  (fee_rate fit Z K hb ha).mono fun n L => price_le Z K (sched n L) (sizes n L)

#print axioms fee
#print axioms scan_rate
#print axioms close_rate
#print axioms frame_rate
#print axioms side_rate
#print axioms pair_rate
#print axioms bill_rate
#print axioms fee_rate
#print axioms price_le
#print axioms uniform
#print axioms price_rate
end CVPRelease.OrientRate
