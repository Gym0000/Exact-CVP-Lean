import ExactCVP.ReleaseDenomRAMFootprint

/-! # Caller contract with cumulative charges on the same supported path -/

namespace CVPRelease.DenomRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program run run_add instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At fragment SameOutside)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (writeTarget WritePrefix)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun)

variable {P : Program} {x y : State} {W : Window} {m u : Memory}
  {s dst l w : ℕ} {q : Fin l → Pair}

open LinftySVP.Algorithm (WellFormed)

/-- An explicit bill for a run. Every summand is the cost of the actual
fetched instruction in the actual pre-instruction memory. -/
def Billed (P : Program) (x y : State) (k : ℕ) : Prop :=
  ∃ (v : ℕ → State) (op : ℕ → LinftySVP.Algorithm.Instr),
    (∀ j ≤ k, run P j x = PMF.pure (v j)) ∧ v 0 = x ∧ v k = y ∧
    (∀ j < k, P[(v j).pc]? = some (op j) ∧ run P 1 (v j) = PMF.pure (v (j+1))) ∧
    ∀ j ≤ k, (v j).time = x.time +
      ∑ i ∈ Finset.range j, instructionCost (v i).mem (op i)

theorem Records.billed {es : List Effect} (h : Records P x es)
    (law : run P es.length x = PMF.pure y) : Billed P x y es.length := by
  have paths (j : ℕ) : ∃ v, j ≤ es.length → run P j x = PMF.pure v := by
    by_cases hj : j ≤ es.length
    · obtain ⟨v, hv⟩ := h.pure_at hj
      exact ⟨v, fun _ => hv⟩
    · exact ⟨x, fun e => False.elim (hj e)⟩
  choose v hv using paths
  have zero : v 0 = x := by
    have hx := hv 0 (Nat.zero_le _)
    exact (PMF.mem_support_pure_iff _ _).mp
      (show v 0 ∈ (run P 0 x).support by rw [hx]; simp)
  have last : v es.length = y := by
    have eq := (hv _ le_rfl).symm.trans law
    exact (PMF.mem_support_pure_iff _ _).mp
      (show v es.length ∈ (PMF.pure y).support by rw [← eq]; simp)
  let op : ℕ → LinftySVP.Algorithm.Instr := fun j => P[(v j).pc]?.getD .halt
  have step (j : ℕ) (hj : j < es.length) : P[(v j).pc]? = some (op j) ∧
      run P 1 (v j) = PMF.pure (v (j+1)) ∧
      (v (j+1)).time = (v j).time + instructionCost (v j).mem (op j) := by
    have mem : v j ∈ (run P j x).support := by rw [hv j hj.le]; simp
    obtain ⟨i, z, fetch, _, next, _, cost⟩ := h j hj _ mem
    have eq : op j = i := by simp [op, fetch]
    have path := hv (j+1) hj
    rw [run_add, hv j hj.le, PMF.pure_bind] at path
    have same : v (j+1) = z := (PMF.mem_support_pure_iff _ _).mp
      (show v (j+1) ∈ (PMF.pure z).support by rw [← next, path]; simp)
    exact ⟨by rw [eq, fetch], path, by rw [same, eq, cost]⟩
  refine ⟨v, op, hv, zero, last, fun j hj => ⟨(step j hj).1, (step j hj).2.1⟩, ?_⟩
  intro j hj
  induction j with
  | zero => simp [zero]
  | succ j ih =>
    rw [(step j hj).2.2, ih (Nat.le_of_succ_le hj), Finset.sum_range_succ, Nat.add_assoc]

/-- Everything in this structure refers to one return state in the caller.
The tight write set applies to every reachable prefix. -/
structure Completed (W : Window) (P : Program) (x y : State) (s dst w : ℕ)
    (q : Fin l → Pair) : Prop extends Placed W P x y s dst q where
  bill : Billed P x y (ticks l)
  writesExactly : ∀ a, Hit P x (ticks l) a ↔ a ∈ footprint dst l
  prefixIn : PrefixIn denomText x.mem (ticks l) (footprint dst l)
  frames : ∀ k ≤ ticks l, ∀ v ∈ (run P k x).support, SameOutside (footprint dst l) x.mem v.mem
  events : Records P x (journal s dst q)
  bounded : ∀ e ∈ journal s dst q, Small (tempBits s dst l w) e
  temps : ∀ k ≤ ticks l, ∀ v ∈ (run P k x).support, ∀ a,
    v.mem a = x.mem a ∨ bits (v.mem a) ≤ tempBits s dst l w
  outputs : bits (y.mem 220) ≤ workBits l w ∧
    ∀ i : Fin l, bits (y.mem (dst+i.val)) ≤ workBits l w

/-- General placed theorem with a canonical window, including exact ticks,
all write effects and the full relative charge. No allowance for dirty
memory is required and no code-address limit is an input hypothesis. -/
theorem kernel_placed (src : 257 < s) (dest : 257 < dst)
    (sep : Disjoint (rg s (2*l)) (rg dst l))
    (input : Ready s dst q x.mem) (fit : Fits w q)
    (live : x.halted = false) (here : At P x.pc (code x.pc)) :
    let hi := max (s+2*l) (dst+l)
    ∃ y, Completed (window hi (l*w)) P x y s dst w q ∧
      run P (22*l+10) x = PMF.pure y ∧ y.pc = x.pc + 30 ∧ y.halted = false ∧
      SameOutside (footprint dst l) x.mem y.mem ∧
      y.time ≤ x.time + charge hi (x.pc+30) (l*w) l ∧
      (WellFormed x → y.peak ≤ x.peak + 2 * charge hi (x.pc+30) (l*w) l) ∧
      ∀ fuel, run P (22*l+10+fuel) x = run P fuel y := by
  intro hi
  have lay : Layout (window hi (l*w)) s dst l :=
    ⟨src, dest, le_max_left .., le_max_right .., sep⟩
  obtain ⟨y, path, law, time, peak, _, resume⟩ := charged src dest sep input fit live here
  have pre := prefix_exact lay input
  have frames := (pre P x rfl live here).frame
  have events := writes_recorded src dest sep input P x rfl live here
  have bill := events.billed (y := y) (by rw [journal_length, law])
  rw [journal_length] at bill
  have small := temp_small s dst fit
  rw [← ticks_eq]
  exact ⟨y, ⟨path, bill, hits_iff lay input live here, pre, frames, events, small,
    fun _ hk _ hv => events.word_at small (by rw [journal_length]; exact hk) hv,
    path.result.bounds fit⟩, law, path.pc, path.live, frames _ le_rfl _ path.member,
    time, peak, resume⟩

#print axioms Records.billed
#print axioms kernel_placed

end CVPRelease.DenomRAM
