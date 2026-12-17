import ExactCVP.ReleaseSwitchRateInputs

/-!
# Charging the switch on both paths

The vacant loop is charged at the full host length. Its unused jump
allowance covers both the initial test and the jump over the fresh loop.
-/

namespace CVPRelease.SwitchRate

open ForestArgs (Args)
open ForestLoop (Batch)
open FreshForest (Ports reader)
open ForestSwitch (Children start exitPC price step skipCost)
open SmallDispatch (branchFee)
open TreeTailRate (volume volume_pos fullUnit arenaUnit)
open CVP.Parameters (Cost HasRate)
open LinkRate (scale_rate)

variable {m b len pc : ℕ} {x : Args} {A : Spec.Basis m (15*x.d+x.tail)}
    {t : Fin m → ℚ} {Q : ℚ} {xs : Children x A Q} {p : Ports}

def freshUnit (b : ℕ) :=
  2 * fullUnit (batchCap b) (headUnit (batchCap b)) (headUnit (batchCap b))

/-- Time per unit of volume, including the outer dispatch. -/
def unit (b : ℕ) := 2 * VacantRate.Unit b + (VacantRate.jumpUnit b + freshUnit b)

/-- New memory per unit of volume, including the root array. -/
def spaceUnit (b : ℕ) := VacantRate.treeUnit b + arenaUnit (batchCap b)

theorem freshUnit_rate {B : Cost} (h : HasRate B 0) :
    HasRate (fun n L => freshUnit (B n L)) 0 :=
  let cap := batchCap_rate h
  let head := headUnit_rate cap
  scale_rate 2 (TreeTailRate.fullUnit_rate cap head head)

theorem unit_rate {B : Cost} (h : HasRate B 0) :
    HasRate (fun n L => unit (B n L)) 0 :=
  (scale_rate 2 (VacantRate.Unit_rate h)).add
    ((VacantRate.jumpUnit_rate h).add (freshUnit_rate h))

theorem spaceUnit_rate {B : Cost} (h : HasRate B 0) :
    HasRate (fun n L => spaceUnit (B n L)) 0 :=
  (VacantRate.treeUnit_rate h).add (TreeTailRate.arenaUnit_rate (batchCap_rate h))

theorem start_width (site : pc.size ≤ b) : (start pc).size ≤ VacantRate.width b :=
  (start_bits site).trans (by unfold VacantRate.width VacantRate.scale; omega)

theorem exit_width (site : pc.size ≤ b) (mode : Bool) :
    (exitPC mode pc).size ≤ VacantRate.width b := by
  rw [ForestSwitch.end_eq,ForestSwitch.length]
  have bits : (if mode then 3318 else 3175 : ℕ).size ≤ 12 := by cases mode <;> decide
  exact (TreeTailRate.add_bits site bits).trans (by unfold VacantRate.width VacantRate.scale; omega)

theorem test_le (site : pc.size ≤ b) (count : xs.length.size ≤ b) :
    branchFee (start pc) xs.length.size ≤ VacantRate.jumpUnit b :=
  VacantRate.jump_le (start_width site)
    (count.trans (by unfold VacantRate.width VacantRate.scale; omega))

theorem skip_le (h : VacantRate.Sizes x len pc b) (mode : Bool) :
    skipCost x mode pc ≤ VacantRate.jumpUnit b :=
  VacantRate.skip_le h.toBounds (exit_width h.start mode)

/-- The two branch targets are the true start of the nonempty loop and
the exit after its entire installed image. No chart hypotheses are used. -/
theorem vacant_price (h : VacantRate.Sizes x len pc b) (mode : Bool) (p : Ports)
    (A : Spec.Basis m (15*x.d+x.tail)) (t : Fin m → ℚ) (Q : ℚ) :
    price x A t Q [] mode p len pc ≤ volume x.reps x.arrivals x.cap * (2 * VacantRate.Unit b) := by
  have both := VacantRate.wrapped_le h (start_width h.start) (exit_width h.start mode)
  rw [price,dite_eq_right (by simp),← Nat.add_assoc,← Nat.mul_assoc]
  apply both.trans
  apply Nat.mul_le_mul_right
  have := volume_pos x
  change volume x.reps x.arrivals x.cap + 1 ≤ _
  omega

theorem fresh_cost (h : Inputs x A t Q xs p len pc b) (ne : 0 < xs.length)
    (full : LinearIndependent ℚ A.col) (pos : 0 < Q) (mode : Bool) :
    FreshForest.cost mode x p (reader x A t Q xs ne) (start pc) ≤
      volume x.reps x.arrivals x.cap * freshUnit b :=
  TreeTailRate.cost_le_separate (h.tail_inputs ne full pos) (h.head ne full pos mode)

theorem fresh_price (h : Inputs x A t Q xs p len pc b) (ne : 0 < xs.length)
    (full : LinearIndependent ℚ A.col) (pos : 0 < Q) (mode : Bool) :
    price x A t Q xs mode p len pc ≤
      volume x.reps x.arrivals x.cap * (VacantRate.jumpUnit b + freshUnit b) := by
  rw [price,dite_eq_left ne,Nat.mul_add]
  exact Nat.add_le_add ((test_le h.start h.children).trans (Nat.le_mul_of_pos_left _ (volume_pos x)))
    (fresh_cost h ne full pos mode)

/-- The numerical price has no entry-state or success premise. -/
theorem price_le (h : Inputs x A t Q xs p len pc b) (ok : ChartOK A Q xs) (mode : Bool) :
    price x A t Q xs mode p len pc ≤ volume x.reps x.arrivals x.cap * unit b := by
  by_cases ne : 0 < xs.length
  · exact (fresh_price h ne (ok ne).1 (ok ne).2 mode).trans
      (Nat.mul_le_mul_left _ (Nat.le_add_left ..))
  · have empty : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (not_lt.mp ne))
    rw [empty]
    exact (vacant_price h.toSizes mode p A t Q).trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..))

/-- Pay for one tree and its share of the concatenation. The coefficient
of the quota is independent of the number of arrivals. -/
theorem storage_le (h : Inputs x A t Q xs p len pc b) (ok : ChartOK A Q xs) :
    x.cap*(Batch.fromArgs x).n + step x A t Q xs ≤ (x.arrivals+x.cap+1)*spaceUnit b := by
  rw [step]
  split
  · rename_i ne
    have inputs := (h.tail_inputs ne (ok ne).1 (ok ne).2).batch
    apply le_trans _ (Nat.mul_le_mul_left _ (Nat.le_add_left ..))
    rw [arenaUnit,Nat.mul_add (x.arrivals+x.cap+1) (batchCap b)]
    exact Nat.add_le_add (Nat.mul_le_mul (by omega) inputs.dim)
      (TreeTailRate.reserve_le inputs.toShape)
  · exact (VacantRate.reserve_le h.toBounds).trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..))

theorem step_le (h : Inputs x A t Q xs p len pc b) (ok : ChartOK A Q xs) :
    step x A t Q xs ≤ (x.arrivals+x.cap+1)*spaceUnit b :=
  (Nat.le_add_left ..).trans (storage_le h ok)

/-- The slot reservation occurs only once, before the first iteration. -/
theorem last_eq (x : Args) (inc : ℕ) :
    (Batch.fromArgs x).last inc = x.f + x.reps*(x.cap*(Batch.fromArgs x).n + inc) := by
  rw [Batch.last,Batch.start,Batch.slots]
  change x.f+x.reps*x.cap*(Batch.fromArgs x).n+x.reps*inc = _
  rw [Nat.add_assoc,Nat.mul_assoc,Nat.mul_add x.reps]

theorem last_le (h : Inputs x A t Q xs p len pc b) (ok : ChartOK A Q xs) :
    (Batch.fromArgs x).last (step x A t Q xs) ≤
      x.f + volume x.reps x.arrivals x.cap * spaceUnit b := by
  rw [last_eq,volume,Nat.mul_assoc x.reps (x.arrivals+x.cap+1)]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (storage_le h ok)) _

theorem growth_le (h : Inputs x A t Q xs p len pc b) (ok : ChartOK A Q xs) :
    (Batch.fromArgs x).last (step x A t Q xs) - x.f ≤
      volume x.reps x.arrivals x.cap * spaceUnit b := by
  have := last_le h ok
  omega

#print axioms freshUnit
#print axioms unit
#print axioms spaceUnit
#print axioms unit_rate
#print axioms spaceUnit_rate
#print axioms test_le
#print axioms skip_le
#print axioms vacant_price
#print axioms fresh_cost
#print axioms fresh_price
#print axioms price_le
#print axioms storage_le
#print axioms step_le
#print axioms last_eq
#print axioms last_le
#print axioms growth_le

end CVPRelease.SwitchRate
