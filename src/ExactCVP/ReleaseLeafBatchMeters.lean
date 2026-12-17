import ExactCVP.ReleaseLeafBatchPaths

/-! Real fetched instructions, charged clock and peak on a stopped random path. -/

namespace CVPRelease.LeafBatch

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open PickRow (Bases)
open EndLeaf (Request FreshLayout FreshInput FreshExecution freshWrites freshText)
open CVPRelease.Flow (Segment Exit)

variable {d r D c : ℕ}
variable {J : Job d r D c} {m u v : Memory} {i j : ℕ} {s z : State} {P : Program}

open LinftySVP.Algorithm (Instr run_one step_const constState step_deterministic)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget step_outside)

variable {lo hi n : ℕ} {E : Finset ℕ} {q : ℕ → State} {op : ℕ → Instr}

/-- Values at times strictly less than n identify the fetched instructions.
The state sequence includes the actual state at time n. -/
structure Trace (P : Program) (lo hi : ℕ) (E : Finset ℕ) (s z : State)
    (n : ℕ) (q : ℕ → State) (op : ℕ → Instr) : Prop where
  start : q 0 = s
  finish : q n = z
  active : ∀ j ≤ n, (q j).halted = false
  inside : ∀ j < n, lo ≤ (q j).pc ∧ (q j).pc < hi
  fetched : ∀ j < n, P[(q j).pc]? = some (op j)
  writes : ∀ j < n, ∀ a, writeTarget (q j).mem (op j) = some a → a ∈ E
  next : ∀ j < n, q (j+1) ∈ (LinftySVP.Algorithm.step P (q j)).support
  time : ∀ j < n, (q (j+1)).time = (q j).time + instructionCost (q j).mem (op j)
  peak : ∀ j < n, (q (j+1)).peak = max (q j).peak (space (q (j+1)).mem)

private theorem cost_step (on : s.halted = false) (live : z.halted = false)
    (hz : z ∈ (LinftySVP.Algorithm.step P s).support) :
    ∃ op, P[s.pc]? = some op ∧ z.time = s.time + instructionCost s.mem op ∧
      z.peak = max s.peak (space z.mem) := by
  simp only [LinftySVP.Algorithm.step,FasterSVP.RAM.step,on,Bool.false_eq_true,ite_false] at hz
  split at hz
  · obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
    cases live
  · obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
    cases live
  · rename_i r get
    obtain ⟨b,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    exact ⟨.randBit r,get,rfl,rfl⟩
  · rename_i i _ _ get
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
    exact ⟨i,get,rfl,rfl⟩

theorem Route.trace (a : Route P lo hi E s z n) :
    ∃ q op, Trace P lo hi E s z n q op := by
  induction a with
  | nil on =>
    exact ⟨fun _ => _,fun _ => .halt,rfl,rfl,fun _ _ => on,
      fun _ h => (Nat.not_lt_zero _ h).elim,fun _ h => (Nat.not_lt_zero _ h).elim,
      fun _ h => (Nat.not_lt_zero _ h).elim,fun _ h => (Nat.not_lt_zero _ h).elim,
      fun _ h => (Nat.not_lt_zero _ h).elim,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | @cons s y z n on inside wr move tail ih =>
    obtain ⟨q,op,t⟩ := ih
    obtain ⟨f,get,cost,peak⟩ := cost_step on tail.live move
    let states : ℕ → State := fun j => Nat.casesOn j s q
    let ops : ℕ → Instr := fun j => Nat.casesOn j f op
    refine ⟨states,ops,rfl,t.finish,?_,?_,?_,?_,?_,?_,?_⟩
    · rintro (_|j) hj
      · exact on
      · exact t.active j (Nat.le_of_succ_le_succ hj)
    · rintro (_|j) hj
      · exact inside
      · exact t.inside j (Nat.lt_of_succ_lt_succ hj)
    · rintro (_|j) hj
      · exact get
      · exact t.fetched j (Nat.lt_of_succ_lt_succ hj)
    · rintro (_|j) hj
      · exact wr f get
      · exact t.writes j (Nat.lt_of_succ_lt_succ hj)
    · rintro (_|j) hj
      · change q 0 ∈ (LinftySVP.Algorithm.step P s).support
        rwa [t.start]
      · exact t.next j (Nat.lt_of_succ_lt_succ hj)
    · rintro (_|j) hj
      · change (q 0).time = s.time + instructionCost s.mem f
        rwa [t.start]
      · exact t.time j (Nat.lt_of_succ_lt_succ hj)
    · rintro (_|j) hj
      · change (q 0).peak = max s.peak (space (q 0).mem)
        rwa [t.start]
      · exact t.peak j (Nat.lt_of_succ_lt_succ hj)

theorem Trace.between (a : Trace P lo hi E s z n q op) (ij : i ≤ j) (hj : j ≤ n) :
    q j ∈ (run P (j-i) (q i)).support ∧ SameOutside E (q i).mem (q j).mem := by
  induction j,ij using Nat.le_induction with
  | base =>
    rw [Nat.sub_self]
    exact ⟨(PMF.mem_support_pure_iff ..).mpr rfl,SameOutside.refl _ _⟩
  | succ j ij ih =>
    obtain ⟨before,fr⟩ := ih (by omega)
    have next := a.next j hj
    constructor
    · rw [show j+1-i = j-i+1 by omega,run_add,PMF.mem_support_bind_iff]
      exact ⟨_,before,by rwa [run_one]⟩
    · intro l away
      refine Eq.trans (step_outside P (q j) (q (j+1)) l ?_ next) (fr _ away)
      intro _ inst fetch hit
      obtain rfl := Option.some.inj (fetch.symm.trans (a.fetched j hj))
      exact away (a.writes j hj l hit)

theorem Trace.meters (a : Trace P lo hi E s z n q op) (hj : j ≤ n) :
    (q j).time = s.time + ∑ i ∈ Finset.range j, instructionCost (q i).mem (op i) ∧
    (q j).peak = max s.peak ((Finset.range j).sup fun i => space (q (i+1)).mem) := by
  induction j with
  | zero => simp [a.start]
  | succ j ih =>
    obtain ⟨time,peak⟩ := ih (by omega)
    constructor
    · rw [Finset.sum_range_succ,← Nat.add_assoc,← time,a.time j hj]
    · rw [Finset.range_add_one,Finset.sup_insert]
      change _ = max s.peak (max (space (q (j+1)).mem)
        ((Finset.range j).sup fun i => space (q (i+1)).mem))
      rw [max_comm (space _),← max_assoc,← peak,a.peak j hj]

theorem Trace.during (a : Trace P lo hi E s z n q op) {T : ℕ} (bound : z.time ≤ s.time+T)
    (hj : j ≤ n) :
    q j ∈ (run P j s).support ∧ SameOutside E s.mem (q j).mem ∧
    (q j).time ≤ s.time+T ∧ (q j).peak ≤ TapeRAM.baseline s+2*T ∧
    space (q j).mem ≤ TapeRAM.baseline s+2*T := by
  have first := a.between (Nat.zero_le j) hj
  rw [a.start,Nat.sub_zero] at first
  have last := (a.between hj le_rfl).1
  rw [a.finish] at last
  have time := (FasterSVP.RAM.run_time_mono _ _ _ _ last).trans bound
  have grow := TapeRAM.run_growth first.1
  have now : TapeRAM.baseline (q j) ≤ TapeRAM.baseline s+2*T := by omega
  exact ⟨first.1,first.2,time,(le_max_left ..).trans now,(le_max_right ..).trans now⟩

theorem Trace.fees (a : Trace P lo hi E s z n q op) {T : ℕ} (bound : z.time ≤ s.time+T) :
    z.time = s.time + ∑ i ∈ Finset.range n, instructionCost (q i).mem (op i) ∧
    (∑ i ∈ Finset.range n, instructionCost (q i).mem (op i)) ≤ T ∧
    z.peak = max s.peak ((Finset.range n).sup fun i => space (q (i+1)).mem) := by
  have m := a.meters le_rfl
  rw [a.finish] at m
  exact ⟨m.1,by omega,m.2⟩

#print axioms Route.trace
#print axioms Trace.between
#print axioms Trace.meters
#print axioms Trace.during
#print axioms Trace.fees

end CVPRelease.LeafBatch
