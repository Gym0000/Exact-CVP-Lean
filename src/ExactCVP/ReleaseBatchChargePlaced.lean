import ExactCVP.ReleaseBatchChargeLoop

/-!
# Using the bounds on placed batches

Each interval starts in the caller's actual state. Only the deterministic
entry convention and a time and space contract are needed for execution.
The caller supplies the intervening host work separately.
-/

namespace CVPRelease.BatchCharge

open Spec (Basis svpBits cvpBits)
open CVP.Parameters (Cost)
open LinftySVP.Algorithm (Program State EveryExecution)
open CVPRelease.Flow (Exit Segment)
open SVPBoost (Tape)
open InputBounds (History)

variable {m n r k f p out d base b L : ℕ} {H S : Program} {s : State}
  {Q : Basis m r} {B : Basis m n} {x : Greedy.Tapes n} {U F P I : Cost}

/-- The exact physical entry hypotheses. The rows can abut the request.
There is no condition on the previous contents of the row buffer. -/
structure Entry (H S : Program) (f p out d base k : ℕ) (s : State) (Q : Basis m r) : Prop where
  ready : Decode.Start f p out d r s (svpBits Q)
  high : 258 ≤ base
  room : base+k*r ≤ p
  count : s.mem 125 = (k : ℤ)
  ptr : s.mem 126 = (base : ℤ)
  placed : Guest.Placed H s.pc (Dyn.program s.pc S)

/-- Per-exit agreement, stronger than equality of the two marginals. -/
theorem Execution.read {μ : PMF (Exit (Tape r))} {z : Exit (Tape r)}
    (h : Execution H S f p out d base b k s Q μ) (hz : z ∈ μ.support) :
    Dyn.read z.state.mem base r k = z.value.map (fun o => o.getD 0) := by
  obtain ⟨_, _, _, _, rows, len, _⟩ := h.valid z hz
  rw [← len]
  have eq : Dyn.read z.state.mem base r z.value.length =
      List.ofFn (fun i : Fin z.value.length => (z.value.get i).getD 0) :=
    congrArg List.ofFn (funext fun i => funext (rows i))
  have mapped := congrArg (List.map fun o : SVPBoost.Reply r => o.getD 0) (List.ofFn_get z.value)
  rw [List.map_ofFn] at mapped
  exact eq.trans mapped

/-- The observation clock is exactly U r l. Rejected and incorrect
observations have the same support guarantee as correct replies. -/
theorem placed (path : History B S U x L) (i : Fin n)
    (entry : Entry H S f p out d base (Driver.rounds n) s (Greedy.query B x i))
    (bounded : let bs := svpBits (Greedy.query B x i)
               let a := U (n-i.val) bs.length
               EveryExecution S bs (a+1) a a (fun _ => True)) :
    let Q := Greedy.query B x i
    let a := U (n-i.val) (svpBits Q).length
    let k := Driver.rounds n
    ∃ μ, Execution H S f p out d base a k s Q μ ∧
      μ.map Exit.value = Greedy.batch S U k Q ∧
      μ.map (fun y => Dyn.read y.state.mem base (n-i.val) k) =
        (Greedy.batch S U k Q).map (List.map (fun o => o.getD 0)) ∧
      ∃ z ∈ μ.support, z.value = x i ∧
        Dyn.read z.state.mem base (n-i.val) k = (x i).map (fun o => o.getD 0) := by
  intro Q a k
  obtain ⟨μ, run⟩ := execute entry.ready entry.high entry.room
    (by unfold Driver.rounds; omega) entry.count entry.ptr entry.placed bounded
  have actual : x i ∈ (μ.map Exit.value).support := by
    rw [run.law]
    exact (SVPBoost.tapes_support _).mpr (path.realized i)
  obtain ⟨z, hz, value⟩ := (PMF.mem_support_map_iff ..).mp actual
  refine ⟨μ, run, run.law, Dyn.observed run.complete, z, hz, value, ?_⟩
  rw [run.read hz, value]

/-- At the public budget the same coupled law resumes with the physical
remaining fuel of each exit. -/
theorem placed_budget (path : History B S U x L) (i : Fin n)
    {μ : PMF (Exit (Tape (n-i.val)))}
    (run : let Q := Greedy.query B x i
           Dyn.Complete H S f p out d base (U (n-i.val) (svpBits Q).length)
             (Driver.rounds n) s Q μ)
    (hf : f ≤ F n L) (hp : p ≤ P n L) (hi : s.pc ≤ I n L) :
    let charge := batchBudget S U F P I n L
    Segment H s charge μ ∧ ∀ y ∈ μ.support,
      y.state.time ≤ s.time + charge ∧ y.state.peak ≤ s.peak + 2 * charge := by
  intro charge
  obtain ⟨_, _, ticks, cost⟩ := batch path i hf hp hi
  refine ⟨run.physical.weaken (ticks.trans cost), fun y hy => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, time, peak⟩ := run.valid y hy
  have elapsed := time.trans (Nat.add_le_add_left cost _)
  exact ⟨elapsed, peak.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.sub_le_iff_le_add'.mpr elapsed)) _)⟩

/-- The resource projection works for every supported exit of any
coupling certified by Dyn.Complete at the given queries. -/
theorem physical_totals (path : History B S U x L)
    (s : Fin n → State) (f p out d base : Fin n → ℕ)
    {μ : (i : Fin n) → PMF (Exit (Tape (n-i.val)))}
    (runs : ∀ i : Fin n, let Q := Greedy.query B x i
      Dyn.Complete H S (f i) (p i) (out i) (d i) (base i) (U (n-i.val) (svpBits Q).length)
        (Driver.rounds n) (s i) Q (μ i))
    (y : (i : Fin n) → Exit (Tape (n-i.val))) (hy : ∀ i, y i ∈ (μ i).support)
    (hf : ∀ i, f i ≤ F n L) (hp : ∀ i, p i ≤ P n L) (hi : ∀ i, (s i).pc ≤ I n L) :
    let pc := fun i => (s i).pc
    let price := totalPrice B x S U f p pc
    (∑ i, (y i).ticks) ≤ totalTicks B x U ∧ totalTicks B x U ≤ price ∧
    (∑ i, ((y i).state.time - (s i).time)) ≤ price ∧
    (∑ i, ((y i).state.peak - (s i).peak)) ≤ 2 * price ∧
    price ≤ budget S U F P I n L := by
  intro pc price
  have elapsed : (∑ i, ((y i).state.time - (s i).time)) ≤ price := by
    unfold price
    rw [totalPrice_eq]
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨_, _, _, _, _, _, _, time, _⟩ := (runs i).valid (y i) (hy i)
    exact Nat.sub_le_iff_le_add'.mpr time
  refine ⟨?_, ticks_le_price .., elapsed, ?_, total_le path f p pc hf hp hi⟩
  · rw [totalTicks_eq]
    exact Finset.sum_le_sum fun i _ => (runs i).physical.bounded (y i) (hy i)
  · refine le_trans ?_ (Nat.mul_le_mul_left 2 elapsed)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨_, _, _, _, _, _, _, _, peak⟩ := (runs i).valid (y i) (hy i)
    exact Nat.sub_le_iff_le_add'.mpr peak

/-- Realize every batch of the *same* supported history in its specified
caller state, and charge all the resulting intervals on the original wire.
The result includes both the outcome-sensitive and uniform prices. -/
theorem placed_history (hB : LinearIndependent ℚ B.col) (t : Fin m → ℚ)
    (hx : x ∈ (Greedy.history B (Driver.rounds n) S U n).support)
    (s : Fin n → State) (f p out d base : Fin n → ℕ)
    (entries : ∀ i : Fin n, Entry H S (f i) (p i) (out i) (d i) (base i) (Driver.rounds n)
      (s i) (Greedy.query B x i))
    (bounded : ∀ i : Fin n, let bs := svpBits (Greedy.query B x i)
                            let a := U (n-i.val) bs.length
                            EveryExecution S bs (a+1) a a (fun _ => True))
    (hf : ∀ i, f i ≤ F n (cvpBits B t).length)
    (hp : ∀ i, p i ≤ P n (cvpBits B t).length)
    (hi : ∀ i, (s i).pc ≤ I n (cvpBits B t).length) :
    let L := (cvpBits B t).length
    let pc := fun i => (s i).pc
    let k := Driver.rounds n
    ∃ (μ : (i : Fin n) → PMF (Exit (Tape (n-i.val)))) (y : (i : Fin n) → Exit (Tape (n-i.val))),
      (∀ i : Fin n, let Q := Greedy.query B x i
        Execution H S (f i) (p i) (out i) (d i) (base i) (U (n-i.val) (svpBits Q).length)
          k (s i) Q (μ i) ∧
        Segment H (s i) (batchBudget S U F P I n L) (μ i) ∧
        (μ i).map Exit.value = Greedy.batch S U k Q ∧
        y i ∈ (μ i).support ∧ (y i).value = x i ∧
        Dyn.read (y i).state.mem (base i) (n-i.val) k = (x i).map (fun o => o.getD 0)) ∧
      (∑ i, (y i).ticks) ≤ totalTicks B x U ∧
      totalTicks B x U ≤ totalPrice B x S U f p pc ∧
      (∑ i, ((y i).state.time - (s i).time)) ≤ pathTotal B x S U f p pc ∧
      pathTotal B x S U f p pc ≤ totalPrice B x S U f p pc ∧
      (∑ i, ((y i).state.peak - (s i).peak)) ≤ 2 * totalPrice B x S U f p pc ∧
      totalPrice B x S U f p pc ≤ budget S U F P I n L := by
  intro L pc k
  have path := InputBounds.history_bounds hB t hx
  choose μ run law _ witness using fun i => placed path i (entries i) (bounded i)
  choose y hy value read using witness
  obtain ⟨steps, ticks, _, peak, total⟩ := physical_totals path s f p out d base
    (fun i => (run i).complete) y hy hf hp hi
  refine ⟨μ, y, fun i => ⟨run i, (placed_budget path i (run i).complete
    (hf i) (hp i) (hi i)).1, law i, hy i, value i, read i⟩,
    steps, ticks, ?_, pathTotal_le path f p pc, peak, total⟩
  rw [pathTotal_eq]
  apply Finset.sum_le_sum
  intro i _
  have bound := (run i).time (hy i)
  rw [value i] at bound
  exact Nat.sub_le_iff_le_add'.mpr bound

#print axioms Entry
#print axioms Execution.read
#print axioms placed
#print axioms placed_budget
#print axioms physical_totals
#print axioms placed_history

end CVPRelease.BatchCharge
