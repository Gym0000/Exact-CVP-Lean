import ExactCVP.ReleaseKernelFeePair

/-!
# Summing full orientation charges over a grid

Allocation is computed first from data widths alone. Time is then priced
using the bit length of the entire allocation and an independent allowance
for the initial pointer and intervening host allocations.
-/

namespace CVPRelease.KernelFee

open CVP.Parameters (Schedule Cost HasRate Fits gamma beta)
open LinftySVP.Algorithm (Program State)
open GroupGate (Data Input)
open GroupKernel (growth price program)
open LinkRate (const_rate addressBits_rate)

variable {m n L k K : ℕ} {c : Schedule} {ρ δ : ℝ} {B F : Cost} {P Z : Program}

/-- Worst-case aggregate increment. Only its bit length is charged as a width. -/
def gridRoom (c : Schedule) (B : Cost) : Cost := fun n L =>
  JoinEnvelope.calls c n L * G n (B n L)

def gridWidth (c : Schedule) (B F : Cost) (len : ℕ) : Cost := fun n L =>
  B n L + (F n L + ShortBits.width (gridRoom c B n L) + 1) + ShortBits.width len

theorem gridRoom_size_rate (fit : Fits c ρ δ) (hb : HasRate B 0) :
    HasRate (fun n L => (gridRoom c B n L).size) 0 :=
  ((addressBits_rate (JoinEnvelope.calls_rate fit)).add (G_size_rate hb)).mono
    fun _ _ => WalkFinish.product_size ..

theorem gridWidth_rate (fit : Fits c ρ δ) (hb : HasRate B 0) (hf : HasRate F 0) (len : ℕ) :
    HasRate (gridWidth c B F len) 0 := by
  unfold gridWidth
  simp only [ShortBits.width_eq]
  exact (hb.add ((hf.add (gridRoom_size_rate fit hb)).add (const_rate 1))).add
    (const_rate len.size)

theorem propagated_rate (fit : Fits c ρ δ) (hb : HasRate B 0) (hf : HasRate F 0)
    (P Z : Program) (K : ℕ) :
    HasRate (gridFee c Z K (gridWidth c B F P.length)) (1 - gamma c + beta c) :=
  gridFee_rate fit Z K (gridWidth_rate fit hb hf _)

variable {D : Fin k → Data m n} {s : Fin k → State} {w base : Fin k → ℕ}

/-- The host contribution is allowed to vary. A constant base suffices for
successive calls starting at, or below, the preceding return pointer. -/
structure Progress (D : Fin k → Data m n) (w base : Fin k → ℕ) : Prop where
  start : ∀ i, i.val = 0 → (D i).p ≤ base i
  step : ∀ i j, j.val = i.val+1 →
    (D j).p + base i ≤ (D i).p + growth (D i) (w i) + base j

theorem Progress.of_results {z : Fin k → State} {x : Fin k → Option (Spec.Coeff n)}
    (out : ∀ i, GroupState.Result (D i) (s i) (GroupKernel.finish (s i).pc Z)
      (GroupKernel.funds (D i) Z K (w i) (s i).pc) (x i) (z i))
    (start : ∀ i, i.val = 0 → (D i).p ≤ base i)
    (step : ∀ i j, j.val = i.val+1 → (D j).p + base i ≤ ((z i).mem 173).toNat + base j) :
    Progress D w base := by
  refine ⟨start,fun i j next => ?_⟩
  obtain ⟨f,word,_,le,_⟩ := (out i).1.row
  have bound := step i j next
  rw [word, Int.toNat_natCast] at bound
  exact bound.trans (Nat.add_le_add_right le _)

theorem Progress.bound {R : ℕ} (q : Progress D w base)
    (inc : ∀ i, growth (D i) (w i) ≤ R) (i : Fin k) :
    (D i).p ≤ base i + i.val * R := by
  cases k
  · exact Fin.elim0 i
  induction i using Fin.induction with
  | zero => simpa using q.start 0 rfl
  | succ j ih =>
    have := q.step j.castSucc j.succ rfl
    have := inc j.castSucc
    rw [Fin.val_succ, Nat.succ_mul]
    rw [Fin.val_castSucc] at ih
    omega

/-- Original scalar hypotheses for one member of a batch. -/
structure Ready (c : Schedule) (L b w : ℕ) (D : Data m n) (s : State) : Prop
    extends GrowthSizes D w b where
  rank : n ≤ b
  schedule : D.c = c
  first : D.u ≤ JoinEnvelope.warmSize c n L
  second : D.v ≤ JoinEnvelope.warmSize c n L
  input : Input D s.mem
  wordsFit : JoinEnvelope.Incoming D w

/-- A certificate for every entry and both pathwise sums. No relationship
between the random choices of different entries is needed. -/
structure Batch (c : Schedule) (B F : Cost) (P Z : Program) (K L : ℕ)
    (D : Fin k → Data m n) (s : Fin k → State) (w base : Fin k → ℕ) : Prop where
  pointers : ∀ i, (D i).p + growth (D i) (w i) ≤ base i + gridRoom c B n L ∧
    ((D i).p + growth (D i) (w i)).size ≤ gridWidth c B F P.length n L
  each : ∀ i, price (D i) P Z (s i) K (w i) ≤ warmFee c Z K (gridWidth c B F P.length) n L
  total : (∑ i, price (D i) P Z (s i) K (w i)) ≤ gridFee c Z K (gridWidth c B F P.length) n L
  cells : (∑ i, growth (D i) (w i)) ≤ gridRoom c B n L

theorem grid (count : k ≤ JoinEnvelope.calls c n L)
    (ready : ∀ i, Ready c L (B n L) (w i) (D i) (s i))
    (site : ∀ i, Guest.Placed P (s i).pc (program (s i).pc Z))
    (q : Progress D w base) (outside : ∀ i, (base i).size ≤ F n L) (K : ℕ) :
    Batch c B F P Z K L D s w base := by
  let W := gridWidth c B F P.length
  have inc (i) := growth_le (ready i).toGrowthSizes
  have ptr (i) : (D i).p + growth (D i) (w i) ≤ base i + gridRoom c B n L ∧
      ((D i).p + growth (D i) (w i)).size ≤ W n L := by
    have le : (D i).p + growth (D i) (w i) ≤ base i + gridRoom c B n L := by
      refine (Nat.add_le_add (q.bound inc i) (inc i)).trans ?_
      rw [Nat.add_assoc, ← Nat.succ_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (i.isLt.trans_le count)) _
    refine ⟨le,(Nat.size_le_size le).trans ((WalkFinish.sum_size ..).trans ?_)⟩
    have := outside i
    simp only [W, gridWidth, ShortBits.width_eq]
    omega
  have each (i) : price (D i) P Z (s i) K (w i) ≤ warmFee c Z K W n L := by
    have r := ready i
    have dim : B n L ≤ W n L := by unfold W gridWidth; omega
    have host : P.length.size ≤ W n L := by
      simp only [W,gridWidth,ShortBits.width_eq]
      exact Nat.le_add_left ..
    have loc := (Nat.size_le_size (Nat.le_add_right ..)).trans (ptr i).2
    have d := placed_sizes (r.toGrowthSizes.mono dim) (r.rank.trans dim) loc host (site i)
    have localCost := price_le d r.input r.wordsFit Z K
    have lists := JoinEnvelope.factor_le r.schedule r.first r.second
    change price (D i) P Z (s i) K (w i) ≤ (D i).factor * Unit (D i).c Z K n (W n L)
      at localCost
    rw [r.schedule] at localCost
    exact localCost.trans (Nat.mul_le_mul_right _ lists)
  exact ⟨ptr,each,JoinEnvelope.sum_le count each,JoinEnvelope.sum_le count inc⟩

/-- The estimates also apply to realized durations and to increments read
from the actual free-pointer word on each supported return. -/
theorem Batch.actual (batch : Batch c B F P Z K L D s w base)
    {ticks : Fin k → ℕ} {z : Fin k → State} {x : Fin k → Option (Spec.Coeff n)}
    (fuel : ∀ i, ticks i ≤ price (D i) P Z (s i) K (w i))
    (clock : ∀ i, (z i).time ≤ (s i).time + price (D i) P Z (s i) K (w i))
    (out : ∀ i, GroupState.Result (D i) (s i) (GroupKernel.finish (s i).pc Z)
      (GroupKernel.funds (D i) Z K (w i) (s i).pc) (x i) (z i)) :
    let total := gridFee c Z K (gridWidth c B F P.length) n L
    (∑ i, ticks i) ≤ total ∧ (∑ i, ((z i).time - (s i).time)) ≤ total ∧
    (∑ i, (((z i).mem 173).toNat - (D i).p)) ≤ gridRoom c B n L := by
  exact ⟨(Finset.sum_le_sum fun i _ => fuel i).trans batch.total,
    (Finset.sum_le_sum fun i _ => Nat.sub_le_iff_le_add'.mpr (clock i)).trans batch.total,
    (Finset.sum_le_sum fun i _ => by
      obtain ⟨f,word,_,le,_⟩ := (out i).1.row
      rw [word,Int.toNat_natCast]
      exact Nat.sub_le_iff_le_add'.mpr le).trans batch.cells⟩

#print axioms gridRoom
#print axioms gridWidth
#print axioms gridRoom_size_rate
#print axioms propagated_rate
#print axioms Progress.of_results
#print axioms Progress.bound
#print axioms grid
#print axioms Batch.actual

end CVPRelease.KernelFee
