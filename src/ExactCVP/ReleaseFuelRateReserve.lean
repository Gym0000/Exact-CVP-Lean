import ExactCVP.ReleaseFuelRateFamily

/-!
# Before any result is known

An allocator can reserve the full raw-root capacity, reuse an old interval,
or use either of the returned cursors. Only an initial width, the PC width
and a bound on additional growth between invocations are needed here.
-/
namespace CVPRelease.FuelRate

open CVP.Parameters (Schedule Cost HasRate Fits alpha)
open FinishRate (cells cellBits total size_add size_rate max_rate)
open LinkRate (const_rate length_rate rank_rate succ_rate)
open LinftySVP.Algorithm (Program State)

variable {sch : Schedule} {n L N P f g j i : ℕ} {C : ℕ → Call} {F : ℕ → ℕ}
    {H : ℕ → Program} {x : ℕ → State} {ρ δ : ℝ}

/-- No occurrence of a survivor count, output address, output count or
correction cap in the placement hypotheses. The canonical basis fields
are part of the old frame. -/
structure Allocation (C : ℕ → Call) (F : ℕ → ℕ) (N P f g : ℕ) : Prop where
  pc : ∀ i < N, (C i).pc.size ≤ P
  source : ∀ i < N, (C i).p + (Spec.basisFields (C i).A).length ≤ (C i).plan.free
  initial : (F 0).size ≤ f
  base : ∀ i < N, (C i).plan.free ≤ F i
  next : ∀ i < N, F (i+1) ≤ capacity (C i) + g

/-- An address increment, never a charge. -/
def reservation (sch : Schedule) (n L : ℕ) :=
  let M := scheduleMass sch n L
  cells L n M M M

def growth (sch : Schedule) (n L g : ℕ) := reservation sch n L + g

def placement (sch : Schedule) (n L P f g : ℕ) :=
  P + (max f (Moves.bits (scheduleMass sch n L) + Moves.bits (growth sch n L g)) + 1)

def originalBits (sch : Schedule) (n L P f g : ℕ) :=
  scheduleBits sch n L (placement sch n L P f g) f (Moves.bits (growth sch n L g))

def originalPrice (sch : Schedule) (n L P f g : ℕ) :=
  scheduleMass sch n L * unit (originalBits sch n L P f g)

theorem Inventory.reserve (data : Inventory sch n L C N) (hi : i < N) :
    capacity (C i) ≤ (C i).plan.free + reservation sch n L := by
  obtain ⟨issued,rank⟩ := data.issued i hi
  have count := FinishRate.counters_le_total (tails C) hi
  have r : (C i).R ≤ scheduleMass sch n L := count.1.trans data.weight
  have k : (C i).K ≤ scheduleMass sch n L := count.2.1.trans data.weight
  exact Nat.add_le_add_left (FinishRate.cells_mono issued.data.rows rank.le r k r) _

namespace Allocation
variable (a : Allocation C F N P f g) (data : Inventory sch n L C N)
include a data

theorem step (hi : i < N) : F (i+1) ≤ F i + growth sch n L g := by
  have le := (a.next i hi).trans (Nat.add_le_add_right (data.reserve hi) g)
  rw [Nat.add_assoc] at le
  exact le.trans (Nat.add_le_add_right (a.base i hi) _)

theorem bound (le : j ≤ N) :
    F j ≤ F 0 + j * growth sch n L g ∧ (F j).size ≤ placement sch n L P f g := by
  have stepAll (i : ℕ) (hi : i < N) := a.step data hi
  have endSize := FinishRate.accumulate_size stepAll le
  have len := Nat.size_le_size ((FinishRate.length_le_total _ _).trans data.weight)
  rw [placement,Moves.bits_eq,Moves.bits_eq]
  exact ⟨FinishRate.accumulate stepAll le,endSize.trans
    ((Nat.add_le_add_right (max_le_max a.initial (Nat.add_le_add_right len _)) _).trans
      (Nat.le_add_left ..))⟩

theorem run : Run sch n L (placement sch n L P f g) f (growth sch n L g) C F N := by
  refine ⟨data,?_,a.initial,a.base,?_⟩
  · intro i hi
    exact ⟨(a.pc i hi).trans (Nat.le_add_right ..),
      (Nat.size_le_size (((Nat.le_add_right ..).trans (a.source i hi)).trans
        (a.base i hi))).trans (a.bound data hi.le).2⟩
  · intro i hi
    have le := (a.next i hi).trans (Nat.add_le_add_right (data.reserve hi) g)
    rw [Nat.add_assoc] at le
    exact le.trans (Nat.add_le_add_right
      ((C i).used_range.1.trans (C i).used_range.2) _)

theorem physical (load : ∀ i < N, Loaded (C i) (x i))
    (here : ∀ i < N, Guest.Placed (H i) (x i).pc (ListFuel.program (x i).pc)) :
    ∃ z k, Physical sch n L (placement sch n L P f g) f (growth sch n L g) C F N H x z k :=
  (a.run data).physical load here

end Allocation

theorem reservation_rate (fit : Fits sch ρ δ) :
    HasRate (fun n L => (reservation sch n L).size) 0 := by
  have hm := size_rate (mass_rate fit)
  exact (FinishRate.cellBits_rate length_rate rank_rate hm hm).mono fun _ _ =>
    FinishRate.cells_size _ _ _ _ le_rfl

theorem growth_rate {G : Cost} (fit : Fits sch ρ δ)
    (gap : HasRate (fun n L => (G n L).size) 0) :
    HasRate (fun n L => (growth sch n L (G n L)).size) 0 :=
  (succ_rate le_rfl (max_rate (reservation_rate fit) gap)).mono fun _ _ => size_add ..

theorem placement_rate {PC Init G : Cost} (fit : Fits sch ρ δ)
    (pc : HasRate PC 0) (init : HasRate Init 0) (gap : HasRate (fun n L => (G n L).size) 0) :
    HasRate (fun n L => placement sch n L (PC n L) (Init n L) (G n L)) 0 := by
  simp only [placement,Moves.bits_eq]
  exact pc.add (succ_rate le_rfl (max_rate init
    ((size_rate (mass_rate fit)).add (growth_rate fit gap))))

/-- Static allocation and arbitrary inter-call growth of rate-zero
bit length preserve the sharper exponent. -/
theorem original_rates {PC Init G : Cost} (fit : Fits sch ρ δ)
    (pc : HasRate PC 0) (init : HasRate Init 0) (gap : HasRate (fun n L => (G n L).size) 0) :
    let W := fun n L => originalBits sch n L (PC n L) (Init n L) (G n L)
    let T := fun n L => originalPrice sch n L (PC n L) (Init n L) (G n L)
    HasRate W 0 ∧ HasRate (fun n L => wordBits (W n L)) 0 ∧
    HasRate T (directExponent sch) ∧ HasRate T (1-alpha sch) := by
  intro W T
  obtain ⟨width,sharp,rate⟩ :=
    schedule_rates fit (placement_rate fit pc init gap) init (growth_rate fit gap)
  have small : HasRate W 0 := by
    simp only [W,originalBits,Moves.bits_eq]
    exact width
  refine ⟨small,wordBits_rate small,?_,?_⟩
  · simp only [T,originalPrice,originalBits,Moves.bits_eq]
    exact sharp
  · simp only [T,originalPrice,originalBits,Moves.bits_eq]
    exact rate

#print axioms reservation
#print axioms growth
#print axioms placement
#print axioms originalBits
#print axioms originalPrice
#print axioms Allocation.bound
#print axioms Allocation.run
#print axioms original_rates

end CVPRelease.FuelRate
