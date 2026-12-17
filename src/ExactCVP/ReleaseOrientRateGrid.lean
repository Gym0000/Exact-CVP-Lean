import ExactCVP.ReleaseOrientRateWarm

/-! # The accumulated time, fuel and cursor increments of the warm scan -/
namespace CVPRelease.OrientRate

open CVP.Parameters (Schedule Cost HasRate Fits gamma beta alpha)
open LinftySVP.Algorithm (Program State)
open OrientFork (Request)
open OrientLink (limit Return price)
open Spec (Coeff)
open CVPRelease.Flow (Exit)
open LinkRate (const_rate addressBits_rate)

variable {m n k K L : ℕ} {c : Schedule} {ρ δ : ℝ} {B A : Cost} {P Z : Program}

/-- One complete invocation per hot repetition. -/
def trials (c : Schedule) : Cost := fun n L =>
  InputBounds.W L * (GridSolve.blockSize c n * 4)

def gridRoom (c : Schedule) (B : Cost) : Cost := fun n L =>
  trials c n L * G c B n L

/-- A bounds the outside contribution to the cursor and the host length
in bits. The extra space used by this grid is included only once. -/
def gridWidth (c : Schedule) (B A : Cost) : Cost := fun n L =>
  A n L + ShortBits.width (gridRoom c B n L) + 1

def gridFee (c : Schedule) (Z : Program) (K : ℕ) (B A : Cost) : Cost := fun n L =>
  trials c n L * fee c Z K B (gridWidth c B A) n L

theorem trials_rate (fit : Fits c ρ δ) : HasRate (trials c) (beta c) :=
  (JoinEnvelope.calls_rate fit).mono fun _ _ => Nat.le_mul_of_pos_left _ (by decide : 0 < 2)

theorem gridRoom_size_rate (fit : Fits c ρ δ) (hb : HasRate B 0) :
    HasRate (fun n L => (gridRoom c B n L).size) 0 :=
  size_mul_rate (addressBits_rate (trials_rate fit)) (G_size_rate fit hb)

theorem gridWidth_rate (fit : Fits c ρ δ) (hb : HasRate B 0) (ha : HasRate A 0) :
    HasRate (gridWidth c B A) 0 := by
  unfold gridWidth
  simp only [ShortBits.width_eq]
  exact (ha.add (gridRoom_size_rate fit hb)).add (const_rate 1)

theorem gridFee_rate (fit : Fits c ρ δ) (Z : Program) (K : ℕ)
    (hb : HasRate B 0) (ha : HasRate A 0) :
    HasRate (gridFee c Z K B A) (1-gamma c+beta c) := by
  rw [add_comm]
  exact (trials_rate fit).mul (fee_rate fit Z K hb (gridWidth_rate fit hb ha))

theorem schedule_rate (fit : Fits c ρ δ) (Z : Program) (K : ℕ)
    (hb : HasRate B 0) (ha : HasRate A 0) :
    HasRate (gridFee c Z K B A) (1-alpha c) :=
  (gridFee_rate fit Z K hb ha).raise (by linarith only [fit.margins.trials])

variable {r : Fin k → Request m n} {base : Fin k → ℕ} {s : Fin k → State}

/-- base counts the initial address plus allocations by intervening
code. Reusing an earlier address is allowed. -/
structure Progress (r : Fin k → Request m n) (base : Fin k → ℕ) : Prop where
  start : ∀ i, i.val = 0 → (r i).F ≤ base i
  step : ∀ i j, j.val = i.val+1 → (r j).F + base i ≤ limit (r i) + base j

theorem Progress.of_returns {e : Fin k → Exit (Coeff n)}
    (out : ∀ i, Return (r i) Z (s i) (e i).value (e i).state)
    (start : ∀ i, i.val = 0 → (r i).F ≤ base i)
    (step : ∀ i j, j.val = i.val+1 → (r j).F + base i ≤ ((e i).state.mem 225).toNat + base j) :
    Progress r base :=
  ⟨start,fun i j next => (step i j next).trans (Nat.add_le_add_right (out i).high _)⟩

theorem Progress.bound {R : ℕ} (p : Progress r base)
    (inc : ∀ i, limit (r i) ≤ (r i).F + R) (i : Fin k) :
    (r i).F ≤ base i + i.val * R := by
  cases k
  · exact Fin.elim0 i
  induction i using Fin.induction with
  | zero => simpa using p.start 0 rfl
  | succ j ih =>
    have := p.step j.castSucc j.succ rfl
    have := inc j.castSucc
    rw [Fin.val_succ,Nat.succ_mul]
    rw [Fin.val_castSucc] at ih
    omega

/-- A pointwise and total estimate, still independent of the guest clock. -/
structure Batch (c : Schedule) (B A : Cost) (P Z : Program) (K L : ℕ)
    (r : Fin k → Request m n) (s : Fin k → State) (base : Fin k → ℕ) : Prop where
  count : k ≤ trials c n L
  addresses : ∀ i, limit (r i) ≤ base i + gridRoom c B n L ∧
    (limit (r i)).size ≤ gridWidth c B A n L
  space : ∀ i, limit (r i) ≤ (r i).F + G c B n L
  each : ∀ i, price (r i) P Z K (s i).pc ≤ fee c Z K B (gridWidth c B A) n L
  total : (∑ i, price (r i) P Z K (s i).pc) ≤ gridFee c Z K B A n L
  cells : (∑ i, (limit (r i) - (r i).F)) ≤ gridRoom c B n L

theorem grid (count : k ≤ trials c n L) (sched : ∀ i, (r i).c = c)
    (data : ∀ i, Inputs (r i) (B n L) (JoinEnvelope.warmSize c n L))
    (p : Progress r base) (old : ∀ i, (base i).size ≤ A n L)
    (host : P.length.size ≤ A n L)
    (site : ∀ i, Guest.Placed P (s i).pc (OrientLink.program (s i).pc Z)) (K : ℕ) :
    Batch c B A P Z K L r s base := by
  have inc (i) : limit (r i) ≤ (r i).F + G c B n L := (data i).space
  have ptr (i) : limit (r i) ≤ base i + gridRoom c B n L ∧
      (limit (r i)).size ≤ gridWidth c B A n L := by
    have le : limit (r i) ≤ base i + gridRoom c B n L := by
      apply (inc i).trans
      apply (Nat.add_le_add_right (p.bound inc i) _).trans
      rw [Nat.add_assoc,← Nat.succ_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (i.isLt.trans_le count)) _
    refine ⟨le,(Nat.size_le_size le).trans ((WalkFinish.sum_size ..).trans ?_)⟩
    have := old i
    rw [gridWidth,ShortBits.width_eq]
    omega
  have each (i) : price (r i) P Z K (s i).pc ≤ fee c Z K B (gridWidth c B A) n L := by
    have hw : P.length.size ≤ gridWidth c B A n L := by unfold gridWidth; omega
    have siteBits := Nat.size_le_size ((Nat.le_add_right ..).trans (placement (site i)))
    have low : (r i).F ≤ limit (r i) := (Nat.le_add_right _ 17).trans (free_limit _)
    exact price_le Z K (sched i)
      ⟨data i,siteBits.trans hw,hw,(Nat.size_le_size low).trans (ptr i).2⟩
  exact ⟨count,ptr,inc,each,JoinEnvelope.sum_le count each,
    JoinEnvelope.sum_le count (fun i => Nat.sub_le_iff_le_add'.mpr (inc i))⟩

/-- The sums cover every combination of supported exits. They charge
only these search segments in the host. -/
theorem Batch.actual {T : ℕ → ℕ} {μ : Fin k → PMF (Exit (Coeff n))}
    (batch : Batch c B A P Z K L r s base)
    (run : ∀ i, Execution (r i) P Z T K (s i) (fee c Z K B (gridWidth c B A) n L)
      (G c B n L) (μ i))
    (e : Fin k → Exit (Coeff n)) (mem : ∀ i, e i ∈ (μ i).support) :
    (∑ i, (e i).ticks) ≤ gridFee c Z K B A n L ∧
    (∑ i, ((e i).state.time - (s i).time)) ≤ gridFee c Z K B A n L ∧
    (∑ i, (((e i).state.mem 225).toNat - (r i).F)) ≤ gridRoom c B n L := by
  have path i := (run i).exactRun
  exact ⟨(Finset.sum_le_sum fun i _ => (path i).segment.bounded _ (mem i)).trans batch.total,
    (Finset.sum_le_sum fun i _ => Nat.sub_le_iff_le_add'.mpr ((path i).post _ (mem i)).2).trans
      batch.total,
    (Finset.sum_le_sum fun i _ => Nat.sub_le_sub_right ((path i).post _ (mem i)).1.high _).trans
      batch.cells⟩

#print axioms trials
#print axioms gridRoom
#print axioms gridWidth
#print axioms gridFee
#print axioms trials_rate
#print axioms gridRoom_size_rate
#print axioms gridWidth_rate
#print axioms gridFee_rate
#print axioms schedule_rate
#print axioms Progress.of_returns
#print axioms Progress.bound
#print axioms grid
#print axioms Batch.actual
end CVPRelease.OrientRate
