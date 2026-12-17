import ExactCVP.ReleaseTrialAggregateTrace

/-!
# Recovering a physical path for each supported exit

The port at entry may depend on the remaining descriptors. The
chronological indices and witnesses below are proof data only.
-/
namespace CVPRelease.TrialAggregate

open LinftySVP.Algorithm (Program State)
open TurnTable (Request)
open TrialFold (Fees fee)
open CVPRelease.Flow (Exit)
open Finset (range)

def ports (which : List Request → Port) (last : Port) (rs : List Request) (i : ℕ) :=
  if i ≤ rs.length then which (rs.drop i) else last

theorem ports_zero (which : List Request → Port) (last : Port) (rs : List Request) :
    ports which last rs 0 = which rs := by simp [ports]

theorem ports_succ (which : List Request → Port) (last : Port) (r : Request)
    (rs : List Request) (i : ℕ) :
    ports which last (r::rs) (i+1) = ports which last rs i := by
  simp [ports]

theorem allowance_succ (r : Request) (rs : List Request) (b : Fees) (i : ℕ) :
    allowance (r::rs) b (i+1) = allowance rs b i := by simp [allowance]

/-- The witness ends at the very same physical state with exactly the
ticks of the coupled exit, including the deterministic close. -/
def History {β : Type} (P : Program) (q : Policy) (n L : ℕ)
    (which : List Request → Port) (last : Port) (rs : List Request)
    (s : State) (y : Exit β) : Prop :=
  ∃ (z : ℕ → State) (ticks : ℕ → ℕ),
    z 0 = s ∧ z (rs.length+1) = y.state ∧
    (∑ i ∈ range (rs.length+1), ticks i) = y.ticks ∧
    Trace P q n L rs (ports which last rs) z ticks
      (allowance rs (q.alloc.fees n L)) (allowance rs (q.price.fees n L))

variable {P : Program} {q : Policy} {n L : ℕ} {s : State}
    {which : List Request → Port} {last : Port} {r : Request} {rs : List Request}
    {α β : Type} {x : Exit α} {y : Exit β}

theorem History.close
    (step : Step P q n L s y.state (cursor (which []) s) (cursor last y.state)
      y.ticks (q.alloc.fees n L).done (q.price.fees n L).done) :
    History P q n L which last [] s y := by
  let z : ℕ → State := fun i => if i = 0 then s else y.state
  refine ⟨z, fun _ => y.ticks, rfl, rfl, by simp, ?_, fun _ _ => le_rfl, fun _ _ => le_rfl⟩
  intro i hi
  have zero : i = 0 := by simpa using hi
  subst i
  simpa [frontier, ports, z, allowance] using step

theorem History.cons
    (step : Step P q n L s x.state (cursor (which (r::rs)) s) (cursor (which rs) x.state)
      x.ticks (fee (q.alloc.fees n L) r) (fee (q.price.fees n L) r))
    (tail : History P q n L which last rs x.state y) :
    History P q n L which last (r::rs) s (y.after x.ticks) := by
  obtain ⟨z,k,start,stop,ticks,tr⟩ := tail
  let state : ℕ → State := fun i => Nat.casesOn i s z
  let fuel : ℕ → ℕ := fun i => Nat.casesOn i x.ticks k
  refine ⟨state, fuel, rfl, stop, ?_, ?_, fun _ _ => le_rfl, fun _ _ => le_rfl⟩
  · rw [List.length_cons, Finset.sum_range_succ']
    change (∑ i ∈ range (rs.length+1), k i) + x.ticks = x.ticks + y.ticks
    rw [ticks, add_comm]
  · intro i hi
    cases i with
    | zero =>
      simp only [frontier, ports_zero, ports_succ, show state 0 = s from rfl,
        show state 1 = x.state from start, show fuel 0 = x.ticks from rfl]
      exact step
    | succ i =>
      rw [List.length_cons, Nat.succ_lt_succ_iff] at hi
      simp only [frontier, ports_succ, allowance_succ]
      exact tr.step i hi

theorem History.bounds {c : CVP.Parameters.Schedule} {I : CVP.Parameters.Cost}
    (h : History P q n L which last rs s y) (cap : Covered c n L rs)
    (start : (cursor (which rs) s).size ≤ I n L) :
    (cursor last y.state).size ≤ width c q I n L ∧
    cursor last y.state ≤ cursor (which rs) s + growth c q I n L ∧
    y.ticks ≤ price c q I n L ∧ y.state.time ≤ s.time + price c q I n L := by
  obtain ⟨z,k,entry,exit,spent,tr⟩ := h
  have first : frontier (ports which last rs) z 0 = cursor (which rs) s := by
    rw [frontier,ports_zero,entry]
  have final : frontier (ports which last rs) z (rs.length+1) = cursor last y.state := by
    simp [frontier,ports,exit]
  have pre := tr.prefixes cap (I := I) (by rw [first]; exact start) (rs.length+1) le_rfl
  rw [← final, ← first, ← spent, ← exit, ← entry]
  exact ⟨pre.bits,pre.limit,pre.fuel,pre.clock⟩

#print axioms ports
#print axioms ports_zero
#print axioms ports_succ
#print axioms allowance_succ
#print axioms History.close
#print axioms History.cons
#print axioms History.bounds

end CVPRelease.TrialAggregate
