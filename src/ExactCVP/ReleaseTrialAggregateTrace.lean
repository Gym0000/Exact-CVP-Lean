import ExactCVP.ReleaseTrialAggregateRecurrence

/-!
# Prefix charges along an actual RAM path

A boundary can select word 212, word 225, or the larger address. The
selection may change at every step. All entries use the current width.
-/

namespace CVPRelease.TrialAggregate

open LinftySVP.Algorithm (Program State Memory run run_add)
open CVP.Parameters (Cost Schedule Fits HasRate alpha)
open TurnTable (Request)
open FlagImage (Stage Local)
open Spec (Basis cvpBits)
open Finset (range)

inductive Port
  | main
  | scratch
  | both

def cursor (p : Port) (z : State) : ℕ :=
  match p with
  | .main => (z.mem 212).toNat
  | .scratch => (z.mem 225).toNat
  | .both => max (z.mem 212).toNat (z.mem 225).toNat

def frontier (p : ℕ → Port) (z : ℕ → State) (i : ℕ) := cursor (p i) (z i)

def allocation (q : Policy) (n L w F : ℕ) :=
  w * factor (q.offset n L) q.d (DenomRAM.addrLen F)

def charge (q : Policy) (n L v F : ℕ) :=
  v * factor (q.offset n L) q.e (DenomRAM.addrLen F)

theorem allocation_eq (q : Policy) (n L w F : ℕ) :
    allocation q n L w F = w * factor (q.offset n L) q.d F.size := by
  rw [allocation,addr_eq]

theorem charge_eq (q : Policy) (n L v F : ℕ) :
    charge q n L v F = v * factor (q.offset n L) q.e F.size := by
  rw [charge,addr_eq]

/-- A local fact about one supported return of the same physical host.
The numerical increment is an upper bound and can cover a decrease. -/
structure Step (P : Program) (q : Policy) (n L : ℕ) (s t : State)
    (F G k w v : ℕ) : Prop where
  path : t ∈ (run P k s).support
  grow : G ≤ F + allocation q n L w F
  ticks : k ≤ charge q n L v F
  time : t.time ≤ s.time + charge q n L v F

variable {P : Program} {q : Policy} {m n L k w v F G b : ℕ} {s t : State}
  {α : Type} {law : PMF α} {out : α → State → Prop} {μ : PMF (Flow.Exit α)}

theorem Step.of_stage (h : Stage P s b law out μ) {y : Flow.Exit α} (hy : y ∈ μ.support)
    (budget : b ≤ charge q n L v F) (room : G ≤ F + allocation q n L w F) :
    Step P q n L s y.state F G y.ticks w v :=
  ⟨h.segment.physical y hy, room, (h.segment.bounded y hy).trans budget,
    (h.post y hy).2.trans (Nat.add_le_add_left budget _)⟩

theorem Step.of_local (h : Local P s t b)
    (budget : b ≤ charge q n L v F) (room : G ≤ F + allocation q n L w F) :
    ∃ k, Step P q n L s t F G k w v := by
  obtain ⟨k,hk,path⟩ := h.run
  exact ⟨k, by rw [path]; exact (PMF.mem_support_pure_iff ..).mpr rfl,
    room, hk.trans budget, h.time.trans (Nat.add_le_add_left budget _)⟩

/-- All visits in order, including one final close. Weights may be
chosen after observing the path. No space or time total is a field. -/
structure Trace (P : Program) (q : Policy) (n L : ℕ) (rs : List Request)
    (p : ℕ → Port) (z : ℕ → State) (ticks room pay : ℕ → ℕ) : Prop where
  step : ∀ i < rs.length + 1, Step P q n L (z i) (z (i+1))
    (frontier p z i) (frontier p z (i+1)) (ticks i) (room i) (pay i)
  alloc : ∀ i < rs.length + 1, room i ≤ allowance rs (q.alloc.fees n L) i
  time : ∀ i < rs.length + 1, pay i ≤ allowance rs (q.price.fees n L) i

def Covered (c : Schedule) (n L : ℕ) (rs : List Request) : Prop :=
  ∀ p : Tariff, total rs (p.fees n L) ≤ envelope c p n L

variable {c : Schedule} {I : Cost} {A : Basis m n} {u : Memory}
    {X Y a N f : ℕ} {rs : List Request} {p : ℕ → Port} {z : ℕ → State}
    {ticks room pay : ℕ → ℕ}

theorem covered_of_counts (tab : TurnTable.Result X a Y b N f u)
    (left : a ≤ InputBounds.W L) (pairs : a*b ≤ InputBounds.W L)
    (reps : N ≤ copies c n) : Covered c n L (TurnTable.read u) := by
  intro r
  rw [total_eq, table_prices tab]
  exact bill_le r c n left pairs reps

theorem covered (g : InputBounds.GridBounds A L)
    (tab : TurnTable.Result X (lowCount A c) Y (highCount A c) (copies c n) f u) :
    Covered c n L (TurnTable.read u) :=
  covered_of_counts tab (g.filtered _) (g.pairs _ _) le_rfl

theorem Trace.physical (h : Trace P q n L rs p z ticks room pay)
    (i : ℕ) (hi : i ≤ rs.length + 1) :
    z i ∈ (run P (∑ j ∈ range i, ticks j) (z 0)).support ∧
    (z i).time = (z 0).time + ∑ j ∈ range i, ((z (j+1)).time - (z j).time) := by
  induction i with
  | zero =>
    rw [Finset.sum_range_zero, Finset.sum_range_zero, Nat.add_zero]
    exact ⟨(PMF.mem_support_pure_iff ..).mpr rfl, rfl⟩
  | succ i ih =>
    obtain ⟨old,eq⟩ := ih (by omega)
    have path := (h.step i hi).path
    have mono := LinkRate.run_time_le path
    rw [Finset.sum_range_succ, run_add, Finset.sum_range_succ]
    exact ⟨(PMF.mem_support_bind_iff ..).mpr ⟨z i, old, path⟩, by omega⟩

/-- Entry, every intermediate boundary and the state after close.
The prefix sums use the actual weights of this path. -/
structure Prefix (P : Program) (c : Schedule) (q : Policy) (I : Cost) (n L : ℕ)
    (p : ℕ → Port) (z : ℕ → State) (ticks room pay : ℕ → ℕ) (i : ℕ) : Prop where
  physical : z i ∈ (run P (∑ j ∈ range i, ticks j) (z 0)).support
  address : frontier p z i ≤ frontier p z 0 + (∑ j ∈ range i, room j) *
    factor (q.offset n L) q.d (width c q I n L)
  limit : frontier p z i ≤ frontier p z 0 + growth c q I n L
  bits : (frontier p z i).size ≤ width c q I n L
  fuel : (∑ j ∈ range i, ticks j) ≤ price c q I n L
  elapsed : (∑ j ∈ range i, ((z (j+1)).time - (z j).time)) ≤ price c q I n L
  clock : (z i).time ≤ (z 0).time + price c q I n L
  spent : (∑ j ∈ range i, max (ticks j) ((z (j+1)).time - (z j).time)) ≤
    (∑ j ∈ range i, pay j) * factor (q.offset n L) q.e (width c q I n L)

theorem Trace.prefixes (h : Trace P q n L rs p z ticks room pay)
    (cap : Covered c n L rs) (start : (frontier p z 0).size ≤ I n L) :
    ∀ i ≤ rs.length + 1, Prefix P c q I n L p z ticks room pay i := by
  intro i hi
  let cost := fun j => max (ticks j) ((z (j+1)).time - (z j).time)
  have spatial := (sum_weights h.alloc).trans (cap q.alloc)
  have temporal := (sum_weights h.time).trans (cap q.price)
  have bound := two_budgets (s := q.offset n L) (d := q.d) (e := q.e)
    (charge := cost) start spatial temporal
    (fun j hj => by rw [← allocation_eq]; exact (h.step j hj).grow)
    (fun j hj => by
      rw [← charge_eq]
      exact max_le (h.step j hj).ticks (Nat.sub_le_iff_le_add'.mpr (h.step j hj).time)) i hi
  rw [← width_eq] at bound
  obtain ⟨addr,bits,spent,full⟩ := bound
  obtain ⟨path,clock⟩ := h.physical i hi
  have elapsed : (∑ j ∈ range i, ((z (j+1)).time - (z j).time)) ≤ price c q I n L :=
    (Finset.sum_le_sum fun _ _ => le_max_right ..).trans full
  exact ⟨path,addr,addr.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (partial_le spatial hi)) _),bits,
    (Finset.sum_le_sum fun _ _ => le_max_left ..).trans full,
    elapsed, clock.trans_le (Nat.add_le_add_left elapsed _),spent⟩

theorem Trace.original {B : Basis m n} {tgt : Fin m → ℚ} {S : Program}
    {U : Cost} {x : Greedy.Tapes n} {ρ δ : ℝ}
    (fit : Fits c ρ δ) (ok : Valid c q) (entryRate : HasRate I 0)
    (full : LinearIndependent ℚ B.col)
    (hx : x ∈ (Greedy.history B (Driver.rounds n) S U n).support)
    (tab : TurnTable.Result X (lowCount (Greedy.replay B x n).basis c)
      Y (highCount (Greedy.replay B x n).basis c) (copies c n) f u)
    (h : Trace P q n (cvpBits B tgt).length (TurnTable.read u) p z ticks room pay)
    (start : (frontier p z 0).size ≤ I n (cvpBits B tgt).length) :
    HasRate (width c q I) 0 ∧ HasRate (price c q I) (1 - alpha c) ∧
      ∀ i ≤ (TurnTable.read u).length + 1,
        Prefix P c q I n (cvpBits B tgt).length p z ticks room pay i :=
  ⟨ok.width_rate fit entryRate, ok.price_rate fit entryRate,
    h.prefixes (covered (replay_grid full tgt hx) tab) start⟩

#print axioms cursor
#print axioms frontier
#print axioms allocation
#print axioms charge
#print axioms charge_eq
#print axioms allocation_eq
#print axioms covered_of_counts
#print axioms Step.of_stage
#print axioms Step.of_local
#print axioms covered
#print axioms Trace.physical
#print axioms Trace.prefixes
#print axioms Trace.original

end CVPRelease.TrialAggregate
