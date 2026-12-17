import ExactCVP.ReleaseFinishRateSchedule

/-! # Uniform original-input bounds for the full family of list returns -/
namespace CVPRelease.FinishRate

open CVP.Parameters (Schedule Cost cold hot labels table HasRate alpha)
open InputBounds (W)
open Finset (range)
open LinftySVP.Algorithm (State Program)

variable {sch : Schedule} {n L P N g f i : ℕ} {s : ℕ → Call} {F : ℕ → ℕ}
  {ρ δ : ℝ}

/-- Number of direct and warm occurrences. The two sides of a warm trial
are counted separately. A prefix or a subset of the calls is allowed. -/
structure Inventory (sch : Schedule) (n L : ℕ) (s : ℕ → Call) (N : ℕ) : Prop where
  data : ∀ i < N, (s i).n = n ∧ GridBounds (s i) L
  split : ∃ I J : Finset ℕ, I ∪ J = range N ∧
    I.card ≤ W L ∧ J.card ≤ W L * (2 * GridSolve.blockSize sch n) ∧
    (∀ i ∈ I, (s i).a = n-labels sch n ∧ (s i).d = cold sch n) ∧
    (∀ i ∈ J, (s i).a = table n ∧ (s i).d = hot sch n)

/-- Use the actual two filtered lists and the actual repetition count. -/
theorem inventory_of_grid {m : ℕ} {A : Spec.Basis m n} {I J : Finset ℕ}
    (grid : InputBounds.GridBounds A L)
    (data : ∀ i < N, (s i).n = n ∧ GridBounds (s i) L)
    (split : I ∪ J = range N)
    (first : I.card ≤ (GridSolve.positions A (cold sch n)).length)
    (second : J.card ≤ (GridSolve.positions A (cold sch n)).length *
      (GridSolve.positions A (hot sch n)).length * (2 * GridSolve.blockSize sch n))
    (left : ∀ i ∈ I, (s i).a = n-labels sch n ∧ (s i).d = cold sch n)
    (right : ∀ i ∈ J, (s i).a = table n ∧ (s i).d = hot sch n) :
    Inventory sch n L s N :=
  ⟨data,I,J,split,first.trans (grid.filtered _),
    second.trans (Nat.mul_le_mul_right _ (grid.pairs _ _)),left,right⟩

theorem Inventory.total_le (h : Inventory sch n L s N) : total s N ≤ massLimit sch n L := by
  rw [total_eq]
  obtain ⟨I,J,split,ic,jc,left,right⟩ := h.split
  have group (T : Finset ℕ) (ht : T ⊆ range N) (a d b : ℕ) (size : T.card ≤ b)
      (params : ∀ i ∈ T, (s i).a = a ∧ (s i).d = d) :
      (∑ i ∈ T, (s i).weight) ≤ b * (listFactor a d * factor n L) := by
    calc
      _ ≤ ∑ _i ∈ T, listFactor a d * factor n L := by
        refine Finset.sum_le_sum fun i hi => ?_
        obtain ⟨eq,bounds⟩ := h.data i (Finset.mem_range.mp (ht hi))
        have le := bounds.weight
        rw [(params i hi).1,(params i hi).2,eq] at le
        exact le
      _ ≤ _ := by rw [Finset.sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ size
  have x := group I (split ▸ Finset.subset_union_left) _ _ _ ic left
  have y := group J (split ▸ Finset.subset_union_right) _ _ _ jc right
  have sum : (∑ i ∈ I ∪ J, (s i).weight) + (∑ i ∈ I ∩ J, (s i).weight) =
      (∑ i ∈ I, (s i).weight) + (∑ i ∈ J, (s i).weight) := Finset.sum_union_inter
  rw [split] at sum
  refine ((Nat.le_add_right ..).trans_eq sum).trans ((Nat.add_le_add x y).trans_eq ?_)
  rw [massLimit, Nat.mul_add, Nat.add_mul]
  simp only [Nat.mul_assoc]

/-- Only widths of the initial cursor and the optional gap are parameters.
This budget works for every admissible call order and every survivor count. -/
def scheduleBits (sch : Schedule) (n L P f g : ℕ) :=
  batchBits (payloadBits n L P) f g (Moves.bits (massLimit sch n L))

def schedulePrice (sch : Schedule) (n L P f g : ℕ) :=
  massLimit sch n L * unit (scheduleBits sch n L P f g)

/-- Cursor and placement hypotheses on the actual sequence. -/
structure ScheduleRun (sch : Schedule) (n L P f g : ℕ) (s : ℕ → Call)
    (F : ℕ → ℕ) (N : ℕ) : Prop where
  inventory : Inventory sch n L s N
  pc : ∀ i < N, (s i).pc.size ≤ P
  initial : (F 0).size ≤ f
  base : ∀ i < N, (s i).p.free ≤ F i
  next : ∀ i < N, F (i+1) ≤ (s i).endAt + g

namespace ScheduleRun

variable (h : ScheduleRun sch n L P f g s F N)
include h

theorem batch : Batch s F N (payloadBits n L P) g := by
  refine ⟨fun i hi => ?_,h.base,h.next⟩
  obtain ⟨eq,bounds⟩ := h.inventory.data i hi
  rw [← eq]
  exact bounds.payload (h.pc i hi)

theorem bits_le :
    batchBits (payloadBits n L P) (F 0).size g.size (total s N).size ≤
      scheduleBits sch n L P f g.size := by
  have ht := Nat.size_le_size h.inventory.total_le
  have hf := h.initial
  rw [scheduleBits,Moves.bits_eq]
  unfold batchBits cellBits
  omega

/-- Both the tighter measured sum and a bound independent of all draws. -/
theorem bounds :
    let w := scheduleBits sch n L P f g.size
    (∑ i ∈ range N, (s i).price) ≤ total s N * unit w ∧
    total s N * unit w ≤ schedulePrice sch n L P f g.size ∧
    (∀ i ≤ N, (F i).size ≤ w) ∧
    ∀ i < N, (s i).price ≤ (s i).weight * unit w ∧ (s i).endAt.size ≤ w := by
  intro w
  have le := unit_mono h.bits_le
  exact ⟨h.batch.sum_price.trans (Nat.mul_le_mul_left _ le),
    Nat.mul_le_mul_right _ h.inventory.total_le,
    fun _ hi => (h.batch.cursor_bits hi).trans h.bits_le,
    fun _ hi => ⟨(h.batch.price hi).trans (Nat.mul_le_mul_left _ le),
      (h.batch.endpoint_bits hi).trans h.bits_le⟩⟩

theorem place {H : Program} {x : State} {r : ℚ} (hi : i < N)
    (ready : Ready (s i) r x) (here : Guest.Placed H x.pc (ListReturn.program x.pc)) :
    let w := scheduleBits sch n L P f g.size
    ∃ z k, Placed (s i) r H x z k ((s i).weight * unit w) ∧ (z.mem 248).toNat.size ≤ w := by
  intro w
  have b := h.bounds.2.2.2 i hi
  obtain ⟨z,k,cert⟩ := placed_of_price ready here b.1
  refine ⟨z,k,cert,?_⟩
  rw [cert.out.next,Int.toNat_natCast]
  exact b.2

end ScheduleRun

theorem schedule_rates {PC Init Gap : Cost}
    (fit : CVP.Parameters.Fits sch ρ δ)
    (pc : HasRate PC 0) (init : HasRate Init 0) (gap : HasRate Gap 0) :
    HasRate (fun n L => scheduleBits sch n L (PC n L) (Init n L) (Gap n L)) 0 ∧
    HasRate (fun n L => schedulePrice sch n L (PC n L) (Init n L) (Gap n L)) (1-alpha sch) := by
  have mass := massLimit_rate fit
  have bits := batchBits_rate (payloadBits_rate pc) init gap (size_rate mass)
  simp only [schedulePrice,scheduleBits,Moves.bits_eq]
  exact ⟨bits,LinkRate.mul_zero_rate mass (unit_rate bits)⟩

/-- The original schedule saving for all postprocessors together, and
rate zero for the last cursor. This includes empty schedules. -/
theorem schedule_rate {PC Init Gap J : Cost} {S : ℕ → ℕ → ℕ → Call} {C : ℕ → ℕ → ℕ → ℕ}
    (fit : CVP.Parameters.Fits sch ρ δ) (pc : HasRate PC 0) (init : HasRate Init 0)
    (gap : HasRate (fun n L => (Gap n L).size) 0)
    (h : ∀ n L, ScheduleRun sch n L (PC n L) (Init n L) (Gap n L) (S n L) (C n L) (J n L)) :
    HasRate (fun n L => ∑ i ∈ range (J n L), (S n L i).price) (1-alpha sch) ∧
    HasRate (fun n L => (C n L (J n L)).size) 0 := by
  obtain ⟨bits,time⟩ := schedule_rates fit pc init gap
  exact ⟨time.mono (fun n L => (h n L).bounds.1.trans (h n L).bounds.2.1),
    bits.mono fun n L => (h n L).bounds.2.2.1 _ le_rfl⟩

#print axioms scheduleBits
#print axioms schedulePrice
#print axioms inventory_of_grid
#print axioms Inventory.total_le
#print axioms ScheduleRun.bounds
#print axioms ScheduleRun.place
#print axioms schedule_rates
#print axioms schedule_rate

end CVPRelease.FinishRate
