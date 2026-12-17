import ExactCVP.ReleaseFuelRateCapacity

/-! # Certified physical calls, additive gaps, and every prefix in one host -/
namespace CVPRelease.FuelRate

open LinftySVP.Algorithm (Program State run run_add bits)
open CVP.Parameters (Schedule Cost HasRate Fits alpha)
open Finset (range)
open FinishRate (total)
open Spec (Basis Coeff)
open ForestInput (moving)
open LinkRate (mul_zero_rate)

variable {sch : Schedule} {m n L N P f g j i : ℕ} {C : ℕ → Call} {F : ℕ → ℕ}
    {H : ℕ → Program} {x z : ℕ → State} {k : ℕ → ℕ}

def scheduleSpace (sch : Schedule) (n L P f g : ℕ) :=
  scheduleMass sch n L * spaceUnit (scheduleBits sch n L P f g)

def elapsed (x z : ℕ → State) (i : ℕ) := (z i).time - (x i).time

/-- Gap i starts after call i and ends at the next entry or the external
continuation. The last gap can have length zero. -/
def gapTime (x z : ℕ → State) (i : ℕ) := (x (i+1)).time - (z i).time

def gapSum (x z : ℕ → State) (j : ℕ) := ∑ i ∈ range j, gapTime x z i

/-- The same states and tick counts serve all prefixes. -/
structure Physical (sch : Schedule) (n L P f g : ℕ) (C : ℕ → Call) (F : ℕ → ℕ) (N : ℕ)
    (H : ℕ → Program) (x z : ℕ → State) (k : ℕ → ℕ) : Prop where
  budget : Run sch n L P f g C F N
  paths : ∀ i < N, Placed (C i) (H i) (x i) (z i) (k i)

theorem Run.physical (h : Run sch n L P f g C F N)
    (load : ∀ i < N, Loaded (C i) (x i))
    (here : ∀ i < N, Guest.Placed (H i) (x i).pc (ListFuel.program (x i).pc)) :
    ∃ z k, Physical sch n L P f g C F N H x z k := by
  have paths (i : ℕ) : ∃ z k, i < N → Placed (C i) (H i) (x i) z k := by
    by_cases hi : i < N
    · obtain ⟨z,k,r⟩ := placed ((h.inventory.issued i hi).1.ready (load i hi)) (here i hi)
      exact ⟨z,k,fun _ => r⟩
    · exact ⟨x i,0,fun lt => (hi lt).elim⟩
  choose z k cert using paths
  exact ⟨z,k,h,cert⟩

namespace Physical
variable (h : Physical sch n L P f g C F N H x z k)
include h

theorem take (le : j ≤ N) : Physical sch n L P f g C F j H x z k :=
  ⟨h.budget.take le,fun i hi => h.paths i (hi.trans_le le)⟩

theorem returned (hi : i < N) :
    let w := scheduleBits sch n L P f g.size
    Return (C i) (H i) (x i) (z i) (k i) w ((C i).weight * unit w) ∧
    ((z i).mem 248).toNat.size ≤ w ∧ ((z i).mem 218).toNat.size ≤ w ∧
    ((z i).mem 41).toNat.size ≤ w ∧
    F (i+1) ≤ ((z i).mem 248).toNat + g := by
  intro w
  have bounds := h.budget.small hi
  have cert := (h.paths i hi).returned bounds.1 bounds.2 (h.budget.price hi)
  have out := cert.path.readback
  rw [out.2.2.1,out.2.1,out.1,Int.toNat_natCast,Int.toNat_natCast,Int.toNat_natCast]
  have endSize := h.budget.endpoint hi
  have room := (C i).capacity.2.1
  exact ⟨cert,endSize,(Nat.size_le_size ((Nat.le_add_right ..).trans room)).trans endSize,
    (Nat.size_le_size ((C i).lengths.1.trans (C i).lengths.2)).trans bounds.1.suffix.roots,
    h.budget.layout.next i hi⟩

/-- Actual elapsed RAM time, actual instruction count, released price,
sparse allocation charges and all cursors use the same observation. -/
theorem sums (le : j ≤ N) :
    let w := scheduleBits sch n L P f g.size
    (∑ i ∈ range j, k i) ≤ ∑ i ∈ range j, elapsed x z i ∧
    (∑ i ∈ range j, elapsed x z i) ≤ ∑ i ∈ range j, (C i).price ∧
    (∑ i ∈ range j, (C i).price) ≤ total (tails C) j * unit w ∧
    total (tails C) j * unit w ≤ schedulePrice sch n L P f g.size ∧
    (∑ i ∈ range j, (C i).weight * spaceUnit w) ≤ scheduleSpace sch n L P f g.size ∧
    (F j).size ≤ w := by
  intro w
  obtain ⟨measured,full⟩ := h.budget.sum_price le
  refine ⟨Finset.sum_le_sum fun i hi =>
      (h.paths i ((Finset.mem_range.mp hi).trans_le le)).price.1,
    Finset.sum_le_sum fun i hi => (h.paths i ((Finset.mem_range.mp hi).trans_le le)).price.2,
    measured,full,?_,h.budget.cursor le⟩
  rw [← Finset.sum_mul]
  have bound := (h.budget.inventory.take le).weight
  rw [FinishRate.total_eq] at bound
  exact Nat.mul_le_mul_right _ bound

theorem time (le : j ≤ N) :
    (∑ i ∈ range j, elapsed x z i) ≤ schedulePrice sch n L P f g.size :=
  (h.sums le).2.1.trans ((h.sums le).2.2.1.trans (h.sums le).2.2.2.1)

/-- An arbitrary prefix may stop in the middle of a hot pair or an
instruction loop. The current instruction count is never rounded up to
a complete next call. -/
theorem partial_time (lt : j < N) {a : ℕ} {v : State}
    (part : a ≤ k j) (hv : v ∈ (run (H j) a (x j)).support) :
    (∑ i ∈ range j, k i) + a ≤ (∑ i ∈ range j, elapsed x z i) + (v.time - (x j).time) ∧
    (∑ i ∈ range j, elapsed x z i) + (v.time - (x j).time) ≤ schedulePrice sch n L P f g.size := by
  have seen := (h.paths j lt).during a part v hv
  have sum := h.time (j := j+1) lt
  rw [Finset.sum_range_succ] at sum
  exact ⟨Nat.add_le_add (h.sums lt.le).1 (by have := PublicCopy.live_ticks hv seen.1; omega),
    (Nat.add_le_add_left (Nat.sub_le_sub_right seen.2.2.1 _) _).trans sum⟩

theorem gaps (extra : ℕ → ℕ) {E : ℕ} (bound : (∑ i ∈ range N, extra i) ≤ E)
    (le : j ≤ N) :
    (∑ i ∈ range j, (k i + extra i)) ≤ ∑ i ∈ range j, (elapsed x z i + extra i) ∧
    (∑ i ∈ range j, (elapsed x z i + extra i)) ≤ schedulePrice sch n L P f g.size + E := by
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  exact ⟨Nat.add_le_add_right (h.sums le).1 _,
    Nat.add_le_add (h.time le) ((Finset.sum_le_sum_of_subset (Finset.range_mono le)).trans bound)⟩

end Physical

/-- Optional links in one host. The intermediate work may draw coins.
The timing assumption on this external work is separate from the links. -/
structure Links (P : Program) (x z : ℕ → State) (between : ℕ → ℕ) (N : ℕ) : Prop where
  step : ∀ i < N, x (i+1) ∈ (run P (between i) (z i)).support
  live : ∀ i < N, (x (i+1)).halted = false

variable {Q : Program} {between : ℕ → ℕ}

theorem Physical.link (h : Physical sch n L P f g C F N (fun _ => Q) x z k)
    (links : Links Q x z between N) (le : j ≤ N) :
    let ticks := ∑ i ∈ range j, (k i + between i)
    let cost := (∑ i ∈ range j, elapsed x z i) + gapSum x z j
    x j ∈ (run Q ticks (x 0)).support ∧
    (x j).time = (x 0).time + cost ∧ ticks ≤ cost ∧
    cost ≤ schedulePrice sch n L P f g.size + gapSum x z j := by
  have reach : x j ∈ (run Q (∑ i ∈ range j, (k i + between i)) (x 0)).support ∧
      (x j).time = (x 0).time + ((∑ i ∈ range j, elapsed x z i) + gapSum x z j) := by
    induction j with
    | zero =>
      rw [gapSum,Finset.range_zero,Finset.sum_empty,Finset.sum_empty,Finset.sum_empty]
      exact ⟨(PMF.mem_support_pure_iff _ _).mpr rfl,rfl⟩
    | succ j ih =>
      obtain ⟨prev,time⟩ := ih (Nat.le_of_succ_le le)
      have p := h.paths j le
      have move := links.step j le
      constructor
      · rw [Finset.sum_range_succ,run_add]
        exact (PMF.mem_support_bind_iff ..).mpr ⟨_,prev,by rw [p.resume]; exact move⟩
      · have := p.charged
        have := PublicCopy.live_ticks move (links.live j le)
        rw [Finset.sum_range_succ,gapSum,Finset.sum_range_succ]
        simp only [gapSum,elapsed,gapTime] at time ⊢
        omega
  refine ⟨reach.1,reach.2,?_,Nat.add_le_add_right (h.time le) _⟩
  rw [Finset.sum_add_distrib]
  exact Nat.add_le_add (h.sums le).1 (Finset.sum_le_sum fun i hi => by
    have lt := (Finset.mem_range.mp hi).trans_le le
    have := PublicCopy.live_ticks (links.step i lt) (links.live i lt)
    unfold gapTime
    omega)

theorem Physical.link_bound (h : Physical sch n L P f g C F N (fun _ => Q) x z k)
    (links : Links Q x z between N) {E : ℕ} (external : gapSum x z N ≤ E) (le : j ≤ N) :
    let T := ∑ i ∈ range j, (k i + between i)
    let B := schedulePrice sch n L P f g.size + E
    T ≤ B ∧ (x j).time ≤ (x 0).time+B ∧ x j ∈ (run Q T (x 0)).support := by
  obtain ⟨law,time,ticks,cost⟩ := h.link links le
  have small : gapSum x z j ≤ E :=
    (Finset.sum_le_sum_of_subset (Finset.range_mono le)).trans external
  exact ⟨ticks.trans (cost.trans (Nat.add_le_add_left small _)),
    time.trans_le (Nat.add_le_add_left (cost.trans (Nat.add_le_add_left small _)) _),law⟩

#print axioms scheduleSpace
#print axioms Run.physical
#print axioms Physical.returned
#print axioms Physical.sums
#print axioms Physical.partial_time
#print axioms Physical.gaps
#print axioms Physical.link
#print axioms Physical.link_bound

end CVPRelease.FuelRate
