import ExactCVP.ReleaseVacantRateRun

/-! # Charging the reservation to the same outside count as the time -/

namespace CVPRelease.VacantRate
open ForestArgs (Args)
open ForestLoop (Batch)
open VacantForest (reserve)
open CVP.Parameters (Cost HasRate)

private def storage (n j L : ℕ) :=
  3*(n*n) + n + (j+1)*n + (n+L+1+1+2*(n+10)) + (n+(n+4))

/-- The drawing steps pay for the dense matrix and the linear terms.
The routing and peeling steps already include the record stride. -/
private theorem storage_le (n j L w : ℕ) :
    storage n j L ≤ EmptyTree.polynomial n j L w w w w w w w w w w w w w := by
  let work := 36+(32+6*((j+2)*n)+7*L+
    (n*(12*n+28)+6*j+31+9*n+6*(j+1)+57+3)+65*((j+2)*n+L)+(100+13*n))
  have height : (j+1)*n ≤ (j+2)*n := Nat.mul_le_mul_right n (Nat.le_succ (j+1))
  have use : 65*((j+2)*n+L) ≤ (j+2)*work :=
    (show 65*((j+2)*n+L) ≤ work by unfold work; omega).trans
      (Nat.le_mul_of_pos_left _ (by omega))
  unfold work at use
  dsimp only [EmptyTree.polynomial, storage]
  omega

private theorem reserve_storage (t : Batch) :
    t.cap*t.n + reserve t ≤ (t.k+t.cap+1)*storage t.n t.j ((t.j+1)*(2*(t.j+1)+1)) := by
  let L := (t.j+1)*(2*(t.j+1)+1)
  let fixed := 3*(t.n*t.n) + t.n + (t.j+1)*t.n
  let records := t.n+L+1+1+2*(t.n+10)
  let slots := t.n+(t.n+4)
  let total := fixed+records+slots
  have a : 15*t.d*t.r ≤ t.n*t.n :=
    Nat.mul_le_mul (Nat.le_add_right ..) (Nat.le_add_left ..)
  calc
    t.cap*t.n + reserve t ≤ t.k*records + t.cap*slots + fixed := by
      unfold reserve
      rw [Front.recordBits_eq, zero_add, Front.groupBits]
      have h := Nat.mul_le_mul_left 2 a
      unfold records slots fixed L
      linarith only [h]
    _ ≤ t.k*total + t.cap*total + total := Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left _ (by unfold total; omega))
      (Nat.mul_le_mul_left _ (by unfold total; omega))) (by unfold total; omega)
    _ = _ := by rw [Nat.add_mul, Nat.add_mul, one_mul]; rfl

variable {x : Args} {b : ℕ}

theorem treeUnit_le (b : ℕ) : treeUnit b ≤ Unit b := by unfold Unit; omega

/-- Count the row slots as well as the per-tree reserve. The slot cost
vanishes when the current rank is zero. -/
theorem reserve_le (h : Bounds x b) :
    x.cap*(Batch.fromArgs x).n + reserve (Batch.fromArgs x) ≤
      (x.arrivals+x.cap+1)*treeUnit b := by
  apply (reserve_storage (Batch.fromArgs x)).trans
  apply Nat.mul_le_mul_left
  apply (storage_le _ _ _ (width b)).trans
  exact polynomial_le h.rank_le h.depth_le h.stride_le le_rfl le_rfl le_rfl le_rfl
    le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl

theorem allocation_le (h : Bounds x b) :
    allocation x ≤ x.reps*(x.arrivals+x.cap+1)*treeUnit b := by
  rw [allocation, Args.slots, Nat.mul_assoc, ← Nat.mul_add, Nat.mul_assoc x.reps]
  exact Nat.mul_le_mul_left _ (reserve_le h)

theorem allocation_unit (h : Bounds x b) : allocation x ≤ factor x * Unit b :=
  (allocation_le h).trans (Nat.mul_le_mul (Nat.le_succ _) (treeUnit_le b))

theorem allocation_rate {X : ℕ → ℕ → Args} {B : Cost} {r : ℝ} (hb : HasRate B 0)
    (hf : HasRate (fun n L => factor (X n L)) r)
    (h : ∀ n L, Bounds (X n L) (B n L)) :
    HasRate (fun n L => allocation (X n L)) r :=
  (LinkRate.mul_zero_rate hf (Unit_rate hb)).mono (fun n L => allocation_unit (h n L))

#print axioms reserve_le
#print axioms allocation_le
#print axioms allocation_rate
end CVPRelease.VacantRate
