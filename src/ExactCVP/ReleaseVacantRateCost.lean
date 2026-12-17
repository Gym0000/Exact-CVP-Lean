import ExactCVP.ReleaseVacantRateUnit

/-! # The 87-instruction initialization, real back edge and final skip -/

namespace CVPRelease.VacantRate
open ForestArgs (Args)
open ForestLoop (Batch header skip fee finalFee)
open VacantForest (bound reserve)
open SmallDispatch (branchFee)
open CVP.Parameters (HasRate Cost)

/-- Repetitions times the original per-tree factor, plus one final unit. -/
def factor (x : Args) := x.reps*(x.arrivals+x.cap+1)+1

variable {x : Args} {len pc b dest target : ℕ}

theorem Bounds.reserve_lt (h : Bounds x b) : reserve (Batch.fromArgs x) < Capacity b :=
  Nat.size_le.mp (h.reserve_bits.trans (by omega))

theorem Bounds.frontier_le (h : Bounds x b) : x.frontier ≤ x.f + Capacity b := by
  apply Nat.add_le_add_left
  exact (Nat.size_le.mp (x.length_bits.trans
    ((Nat.mul_le_mul_left 24 h.scale_le).trans (show 24*scale b ≤ 27*scale b by omega)))).le

theorem jump_le {k : ℕ} (addr : dest.size ≤ width b) (data : k ≤ width b) :
    branchFee dest k ≤ jumpUnit b :=
  Nat.add_le_add (Nat.add_le_add_left addr _) data

theorem header_le (h : Bounds x b) (addr : (pc+2).size ≤ width b) :
    header (Batch.fromArgs x) pc ≤ jumpUnit b :=
  jump_le addr (h.count_bits.trans (by unfold width; omega))

theorem skip_le (h : Bounds x b) (addr : dest.size ≤ width b) :
    skip (Batch.fromArgs x) (reserve (Batch.fromArgs x)) dest ≤ jumpUnit b :=
  jump_le addr (h.last_bits.trans (by unfold width scale; omega))

theorem setup_le (h : Bounds x b) (start : pc.size ≤ scale b) :
    ForestArgs.timeBudget x pc ≤ setupUnit b := by
  apply (ForestArgs.cubic x pc).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  rw [ForestArgs.meter, ScalarBounds.bits_eq_size]
  exact Nat.add_le_add h.scale_le start

theorem offset_le {i : ℕ} (start : pc.size ≤ b+13) (hi : i ≤ 2048) :
    (pc+i).size ≤ scale b :=
  (shifted start hi).trans (by unfold scale; omega)

theorem scale_width (b : ℕ) : scale b ≤ width b := by unfold width; omega

theorem fee_le (h : Bounds x b) (host : len.size ≤ b) (start : pc.size ≤ b+13) :
    let t := Batch.fromArgs x
    fee t (reserve t) (bound t len (pc+87+2)) (pc+87) ≤
      (x.arrivals+x.cap+1)*Unit b := by
  intro t
  have visit : (pc+87+2).size ≤ scale b := by
    rw [Nat.add_assoc]
    exact offset_le start (by decide)
  have loop := (offset_le start (by decide : 87 ≤ 2048)).trans (scale_width b)
  have price := Nat.add_le_add (header_le (pc:=pc+87) h (visit.trans (scale_width b)))
    (Nat.add_le_add (bound_le h host visit) (skip_le h loop))
  refine price.trans ?_
  have jumps : 4*jumpUnit b ≤ (x.arrivals+x.cap+1)*(4*jumpUnit b) :=
    Nat.le_mul_of_pos_left (4*jumpUnit b) (Nat.succ_pos (x.arrivals+x.cap))
  rw [Unit, Nat.mul_add, Nat.mul_add]
  omega

theorem finalFee_le (h : Bounds x b) (start : pc.size ≤ b+13) :
    let t := Batch.fromArgs x
    finalFee t (reserve t) (pc+87) EmptyTree.code ≤ 2*jumpUnit b := by
  intro t
  have visit : (pc+87+2).size ≤ width b := by
    rw [Nat.add_assoc]
    exact (offset_le start (by decide)).trans (scale_width b)
  have exit : (ForestLoop.donePC EmptyTree.code (pc+87)).size ≤ width b := by
    rw [ForestLoop.donePC, ForestLoop.endPC, EmptyTree.length]
    rw [show pc+87+2+1191+1 = pc+1281 by omega]
    exact (offset_le start (by decide)).trans (scale_width b)
  rw [two_mul]
  exact Nat.add_le_add (header_le h visit) (skip_le h exit)

/-- Slack for exactly two surrounding branch charges. The PC may already
have advanced past the initial test on register 150. -/
theorem cost_with_jumps (h : Bounds x b) (host : len.size ≤ b) (start : pc.size ≤ b+13) :
    VacantForest.cost x len pc + 2*jumpUnit b ≤ factor x * Unit b := by
  have setup := setup_le h (start.trans (by unfold scale; omega))
  have visits := Nat.mul_le_mul_left x.reps (fee_le h host start)
  have finish := finalFee_le h start
  have price := Nat.add_le_add setup (Nat.add_le_add visits finish)
  apply (Nat.add_le_add_right price (2*jumpUnit b)).trans
  rw [factor, Nat.add_mul (x.reps*_) 1, one_mul, Nat.mul_assoc x.reps]
  have spare : setupUnit b + 4*jumpUnit b ≤ Unit b := by unfold Unit; omega
  omega

/-- No validity or machine-state premise is needed for the numerical cost. -/
theorem cost_le (h : Sizes x len pc b) :
    VacantForest.cost x len pc ≤ (x.reps*(x.arrivals+x.cap+1)+1)*Unit b :=
  (Nat.le_add_right ..).trans (cost_with_jumps h.toBounds h.host
    (h.start.trans (Nat.le_add_right ..)))

theorem wrapped_le (h : Sizes x len pc b) (branch : target.size ≤ width b)
    (ret : dest.size ≤ width b) :
    branchFee target 0 + VacantForest.cost x len (pc+1) +
      skip (Batch.fromArgs x) (reserve (Batch.fromArgs x)) dest ≤ factor x * Unit b := by
  have first := jump_le branch (Nat.zero_le _)
  have last := skip_le h.toBounds ret
  have cost := cost_with_jumps h.toBounds h.host (shifted h.start (by decide : 1 ≤ 2048))
  omega

/-- A rate bound on the outside factor passes straight through to the
actual program. There is no numerical bound on the incoming addresses. -/
theorem cost_rate {B len pc : Cost} {X : ℕ → ℕ → Args} {r : ℝ}
    (hb : HasRate B 0) (hf : HasRate (fun n L => factor (X n L)) r)
    (sizes : ∀ n L, Sizes (X n L) (len n L) (pc n L) (B n L)) :
    HasRate (fun n L => VacantForest.cost (X n L) (len n L) (pc n L)) r :=
  (LinkRate.mul_zero_rate hf (Unit_rate hb)).mono (fun n L => cost_le (sizes n L))

#print axioms factor
#print axioms jump_le
#print axioms skip_le
#print axioms fee_le
#print axioms finalFee_le
#print axioms cost_le
#print axioms wrapped_le
#print axioms cost_rate
end CVPRelease.VacantRate
