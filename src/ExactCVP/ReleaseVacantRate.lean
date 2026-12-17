import ExactCVP.ReleaseVacantRun
import ExactCVP.ReleaseEmptyTree
import ExactCVP.ReleaseForestRun
import ExactCVP.ReleaseLinkRate
import ExactCVP.ReleaseJoinEnvelope
import ExactCVP.ReleaseVacantRateMaximum
import ExactCVP.ReleaseVacantRateBoundary

/-!
# Uniform finite rates for the empty-child forest loop

* `estimates` and `uniform` apply to all eight input words, even away from
  executable entries. The common bound covers both ranks, the split,
  cap exponent parameter, index, confidence and the three binary widths
  of the incoming cursor, host length and PC. The mode bit is arbitrary.
* `bound_eq` evaluates all three finite maxima at their joint endpoint.
  `charge_of_bits` uses only the widths of the old pointer and counters.
  `reserve_le` and `allocation_le` charge the actual reservation to the
  same outside count. `Capacity` is an independent scalar bound on it.
* `contract` keeps the physical exit and the readback on the same sample.
  The only clean tail used by the entry theorem starts at the computed
  frontier. The concatenation may be dirty. `visit_trace` gives the library
  certificates and actual charges at each visit. `wrapped` also executes
  a caller's test on 150 and return on 113 at arbitrary destinations.
* `forest` identifies the original forest experiment. `original_rate`
  handles both repetition modes. `hot_list_rate` specializes the list call.

Build the suffixes Space, Tree, Maximum, Unit, Cost, Lists, Run, Allocation,
Original, Trace, Boundary and then this entry.
-/

namespace CVPRelease.VacantRate
open ForestArgs (Args rowWords)
open ForestLoop (Batch cursor skip)
open VacantForest (reserve bound args cost)
open LinftySVP.Algorithm (State Program run)
open CVP.Parameters (Cost HasRate)
open FlagImage (Stage)

variable {b len pc : ℕ} {x : Args}

/-- The original rate itself is bounded, including at the largest pointer
and largest counts in the rectangular domain of the price. -/
theorem rate_le (h : Sizes x len pc b) {p old left : ℕ}
    (hp : p ≤ (Batch.fromArgs x).last (reserve (Batch.fromArgs x)))
    (ho : old ≤ x.slots) (hr : left ≤ x.reps) :
    (args (Batch.fromArgs x) p old left).rate len (pc+87+2) ≤ treeUnit b := by
  have addr : (pc+87+2).size ≤ scale b := by
    rw [Nat.add_assoc]
    exact offset_le (h.start.trans (Nat.le_add_right ..)) (by decide)
  exact Nat.le_of_mul_le_mul_left (charge_le h.toBounds h.host addr hp ho hr)
    (Nat.succ_pos (x.arrivals+x.cap))

/-- The complete finite estimate before choosing a rate, a basis, a host
or an execution. The two skip targets are the actual back edge and exit. -/
theorem estimates (h : Sizes x len pc b) :
    let t := Batch.fromArgs x
    let step := reserve t
    let w := x.arrivals+x.cap+1
    bound t len (pc+87+2) ≤ w * Unit b ∧
    x.cap*t.n + step ≤ w * Unit b ∧
    skip t step (pc+87) ≤ Unit b ∧ skip t step (pc+1281) ≤ Unit b ∧
    cost x len pc ≤ (x.reps*w+1)*Unit b ∧
    t.last step ≤ x.f + Capacity b ∧
    t.last step ≤ x.f + (x.reps*w+1)*Unit b ∧
    (t.last step).size ≤ (Capacity b).size ∧ x.slots < Capacity b ∧
    ∀ xs ∈ (answer x).support, xs.length ≤ x.reps*x.cap ∧
      xs.length < Capacity b ∧ (rowWords xs).length < Capacity b ∧
      ∀ v ∈ xs, v = 0 := by
  intro t step w
  have start := h.start.trans (Nat.le_add_right b 13)
  have addr : (pc+87+2).size ≤ scale b := by
    rw [Nat.add_assoc]
    exact offset_le start (by decide)
  have tree := Nat.mul_le_mul_left w (treeUnit_le b)
  have jump : jumpUnit b ≤ Unit b := by unfold Unit; omega
  have skipAt (k : ℕ) (hk : k ≤ 2048) : skip t step (pc+k) ≤ Unit b :=
    (skip_le h.toBounds ((offset_le start hk).trans (scale_width b))).trans jump
  refine ⟨(bound_le h.toBounds h.host addr).trans tree,(reserve_le h.toBounds).trans tree,
    skipAt 87 (by decide),skipAt 1281 (by decide),cost_le h,h.toBounds.last_le,?_,
    h.toBounds.last_bits.trans_eq (Capacity_size b).symm,h.toBounds.slots_lt,?_⟩
  · exact (last_eq x).trans_le (Nat.add_le_add_left (allocation_unit h.toBounds) _)
  · intro xs hx
    obtain ⟨len,small,_,cells,rows⟩ := list_bounds h.toBounds hx
    exact ⟨len,small,cells,rows⟩

/-- The scalar can vary with both original parameters. Neither axis
requires an exception, and the price and capacity are chosen before x. -/
theorem uniform {B : Cost} (hb : HasRate B 0) :
    HasRate (fun n L => Unit (B n L)) 0 ∧
    HasRate (fun n L => (Capacity (B n L)).size) 0 ∧
    ∀ n L x len pc, Sizes x len pc (B n L) →
      cost x len pc ≤ (x.reps*(x.arrivals+x.cap+1)+1)*Unit (B n L) ∧
      allocation x < Capacity (B n L) ∧
      (Batch.fromArgs x).last (reserve (Batch.fromArgs x)) ≤ x.f + Capacity (B n L) ∧
      ∀ xs ∈ (answer x).support, xs.length ≤ x.reps*x.cap ∧ xs.length < Capacity (B n L) ∧
        (rowWords xs).length < Capacity (B n L) := by
  refine ⟨Unit_rate hb,Capacity_rate hb,?_⟩
  intro n L x len pc h
  refine ⟨cost_le h,h.toBounds.allocation_lt,h.toBounds.last_le,?_⟩
  intro xs hx
  obtain ⟨len,small,_,words,_⟩ := list_bounds h.toBounds hx
  exact ⟨len,small,words⟩

/-- The skip always has rate zero. The two per-tree bounds inherit the
rate of the number of arrivals plus the quota and a constant. -/
theorem component_rates {B len pc : Cost} {X : ℕ → ℕ → Args} {r : ℝ}
    (hb : HasRate B 0)
    (sizes : ∀ n L, Sizes (X n L) (len n L) (pc n L) (B n L))
    (work : HasRate (fun n L => (X n L).arrivals+(X n L).cap+1) r) :
    HasRate (fun n L => bound (Batch.fromArgs (X n L)) (len n L) (pc n L+87+2)) r ∧
    HasRate (fun n L => reserve (Batch.fromArgs (X n L))) r ∧
    HasRate (fun n L => let t := Batch.fromArgs (X n L)
      skip t (reserve t) (pc n L+87)) 0 ∧
    HasRate (fun n L => let t := Batch.fromArgs (X n L)
      skip t (reserve t) (pc n L+1281)) 0 := by
  have unit := Unit_rate hb
  have tree := LinkRate.mul_zero_rate work unit
  exact ⟨tree.mono (fun n L => (estimates (sizes n L)).1),
    tree.mono (fun n L => (Nat.le_add_left ..).trans (estimates (sizes n L)).2.1),
    unit.mono (fun n L => (estimates (sizes n L)).2.2.1),
    unit.mono (fun n L => (estimates (sizes n L)).2.2.2.1)⟩

/-- Numerical lengths, without a probability loss or any independence
assumption on the selection of a supported output at each input size. -/
theorem list_rates {B : Cost} {X : ℕ → ℕ → Args} {r : ℝ}
    (hb : HasRate B 0) (sizes : ∀ n L, Bounds (X n L) (B n L))
    (work : HasRate (fun n L => factor (X n L)) r)
    {xs : ∀ n L, Rows (X n L)} (supported : ∀ n L, xs n L ∈ (answer (X n L)).support) :
    HasRate (fun n L => (xs n L).length) r ∧
    HasRate (fun n L => (rowWords (xs n L)).length) r := by
  have count : HasRate (fun n L => (xs n L).length) r := by
    refine work.mono fun n L => ((list_bounds (sizes n L) (supported n L)).1).trans ?_
    unfold factor
    exact (Nat.mul_le_mul_left _ (show (X n L).cap ≤
      (X n L).arrivals + (X n L).cap + 1 by omega)).trans (Nat.le_add_right ..)
  refine ⟨count, (LinkRate.mul_zero_rate count (LinkRate.scale_rate 16 hb)).mono ?_⟩
  intro n L
  rw [ForestArgs.rowWords_length]
  exact Nat.mul_le_mul_left _ (sizes n L).rank_le

/-- The new cursor and actual count retain rate-zero widths for arbitrary
choices of supported exits. No joint law across input sizes is needed. -/
theorem exit_widths {B : Cost} (hb : HasRate B 0) {X : ℕ → ℕ → Args}
    {s z : ℕ → ℕ → State} {xs : ∀ n L, Rows (X n L)}
    (out : ∀ n L, Returned (X n L) (B n L) (s n L) (xs n L) (z n L)) :
    HasRate (fun n L => (cursor (z n L)).size) 0 ∧
    HasRate (fun n L => (xs n L).length.size) 0 ∧
    HasRate (fun n L => (rowWords (xs n L)).length.size) 0 ∧
    HasRate (fun n L => (X n L).frontier.size) 0 := by
  have cap := Capacity_rate hb
  refine ⟨cap.mono ?_, cap.mono ?_, cap.mono ?_, cap.mono ?_⟩
  · exact fun n L => (out n L).bits.trans_eq (Capacity_size _).symm
  · exact fun n L => Nat.size_le_size (out n L).length.le
  · exact fun n L => Nat.size_le_size (out n L).cells.le
  · exact fun n L => (Nat.size_le_size (out n L).low).trans
      ((out n L).bits.trans_eq (Capacity_size _).symm)

/-- The live physical call at any placement. In addition to its exact
charged segment, expose the reusable bound on time, ticks, lists and both
published counters. The placement itself controls the PC width. -/
theorem contract {P : Program} {s : State} (h : Bounds x b) (host : P.length.size ≤ b)
    (valid : x.Valid) (high : 265 ≤ x.f) (input : ForestArgs.Input x s.mem)
    (tail : Guest.Clean x.frontier s.mem) (zero : s.mem 150 = 0) (live : s.halted = false)
    (site : Guest.Placed P s.pc (VacantForest.code s.pc)) :
    let price := (x.reps*(x.arrivals+x.cap+1)+1)*Unit b
    ∃ μ, Execution x b P s (answer x) μ ∧
      Stage P s price (answer x) (Returned x b s) μ ∧
      (∀ fuel ≥ price, run P fuel s = μ.bind (fun e => run P (fuel-e.ticks) e.state)) ∧
      ∀ e ∈ μ.support, let z := e.state
        let xs := AppendRoots.readback (Batch.fromArgs x).n z.mem
        z.pc = s.pc+1281 ∧ z.halted = false ∧ e.ticks ≤ price ∧
        z.time ≤ s.time+price ∧ RouteKeysRAM.Paid P s z e.ticks ∧
        z.mem 113 = (cursor z : ℤ) ∧ x.frontier ≤ cursor z ∧ cursor z ≤ x.f + Capacity b ∧
        cursor z ≤ x.f + price ∧ Guest.Clean (cursor z) z.mem ∧
        xs = e.value ∧ z.mem 117 = (xs.length : ℤ) ∧ z.mem 118 = (x.f : ℤ) ∧ z.mem 119 = 0 ∧
        xs.length ≤ x.reps*x.cap ∧ xs.length < Capacity b ∧
        (rowWords xs).length = xs.length*x.l ∧ x.f+(rowWords xs).length ≤ x.frontier ∧
        (∀ v ∈ xs, v = 0) ∧ (∀ i, 140 ≤ i → i < 160 → z.mem i = s.mem i) ∧
        ∀ i, 256 < i → i < x.f → z.mem i = s.mem i := by
  intro price
  have sizes : Sizes x P.length s.pc b := ⟨h,host,(placement site).2.trans host⟩
  obtain ⟨μ,r⟩ := execute sizes valid high input tail zero live site
  refine ⟨μ,r,r.uniform,r.uniform.segment.resume,?_⟩
  intro e he z xs
  obtain ⟨out,time⟩ := r.uniform.post e he
  have ready := out.atPC.2
  have endpt := ready.upper.trans ((last_eq x).trans_le (Nat.add_le_add_left (allocation_unit h) _))
  have eq : xs = e.value := out.read
  rw [eq]
  exact ⟨out.atPC.1,ready.live,r.uniform.segment.bounded e he,time,r.paid e he,
    ready.header.free,out.low,out.upper,endpt,ready.clean,rfl,out.stored,ready.control.ptr,
    ready.control.remaining,out.count,out.length,out.words,out.space,out.zeros,
    ready.frame.fixed,ready.frame.old⟩

-- Closed code and the scalar formulas
#print axioms ForestArgs.text
#print axioms ForestArgs.image
#print axioms EmptyTree.program
#print axioms EmptyTree.suffix
#print axioms EmptyTree.code
#print axioms ForestLoop.program
#print axioms VacantForest.code
#print axioms VacantForest.reserve
#print axioms scale
#print axioms depth
#print axioms stride
#print axioms width
#print axioms treeUnit
#print axioms setupUnit
#print axioms jumpUnit
#print axioms Unit
#print axioms Capacity
#print axioms factor
#print axioms allocation

-- Numerical, rate and physical conclusions
#print axioms bound_eq
#print axioms bound_le
#print axioms rate_le
#print axioms reserve_le
#print axioms skip_le
#print axioms cost_le
#print axioms estimates
#print axioms Unit_rate
#print axioms Capacity_rate
#print axioms uniform
#print axioms component_rates
#print axioms list_rates
#print axioms exit_widths
#print axioms cost_rate
#print axioms original_rate
#print axioms hot_list_rate
#print axioms list_bounds
#print axioms ready_bounds
#print axioms visit_trace
#print axioms execute
#print axioms forest
#print axioms wrapped
#print axioms contract
#print axioms Boundary.origin
#print axioms Boundary.huge
#print axioms Boundary.equal_ranks
#print axioms Boundary.zero_axis
#print axioms Boundary.dirty_slot
end CVPRelease.VacantRate
