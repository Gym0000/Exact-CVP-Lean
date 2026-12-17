import ExactCVP.ReleaseDockPlaced

/-!
# No early entry into the continuation

The steps witness works for every enclosing program. Compare with a host
that halts on both sides of the fragment to locate each fetch. This also
gives agreement through the return with any other host at the same PC.
-/

namespace CVPRelease.Dock

open CVP.Checks.AVW
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.Machine.Primitives (coinFree)

variable {H K : Program} {s t z : State} {src base N w j k : ℕ} {A B C : HighBits.Edge N}

private def ordinary : Instr → Bool
  | .halt | .randBit _ => false
  | _ => true

private theorem fragment_ordinary (c : Stmt) (pc : ℕ) :
    (fragment ctl c pc).all ordinary = coinFree c := by
  unfold fragment
  induction c generalizing pc with
  | skip => rfl
  | atom op => cases op <;> rfl
  | seq a b ha hb => simp only [locations, List.map_append, List.all_append, ha, hb, coinFree]
  | ifPos r a b ha hb =>
    simp only [locations, List.map_append, List.all_append, List.map_cons, List.map_nil,
      List.all_cons, List.all_nil, ha, hb, coinFree]
    simp [ordinary, Event.instruction, Op.instruction, Bool.and_comm]
  | whilePos r b hb =>
    simp only [locations, List.map_append, List.all_append, List.map_cons, List.map_nil,
      List.all_cons, List.all_nil, hb, coinFree]
    simp [ordinary, Event.instruction, Op.instruction]

theorem no_coin {pc : ℕ} {i : Instr} (hi : i ∈ code pc) :
    i ≠ .halt ∧ ∀ d, i ≠ .randBit d := by
  have all : (code pc).all ordinary = true := by rw [code_eq, fragment_ordinary, deterministic]
  have ok := List.all_eq_true.mp all i hi
  exact ⟨fun eq => Bool.false_ne_true (eq ▸ ok : ordinary .halt = true),
    fun d eq => Bool.false_ne_true (eq ▸ ok : ordinary (.randBit d) = true)⟩

theorem before_return (path : run H k s = PMF.pure t) (live : t.halted = false)
    (hj : j ≤ k) (hz : z ∈ (run H j s).support) :
    z.halted = false ∧ z.time ≤ t.time := by
  obtain ⟨v,hv⟩ := (run H (k-j) z).support_nonempty
  have endState : v ∈ (run H k s).support := by
    rw [← Nat.add_sub_of_le hj, run_add]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨z,hz,hv⟩
  rw [path, PMF.mem_support_pure_iff] at endState
  subst v
  refine ⟨?_, FasterSVP.RAM.run_time_mono H _ z t hv⟩
  by_contra wrong
  rw [run_halted H _ z (Bool.eq_true_of_not_eq_false wrong), PMF.mem_support_pure_iff] at hv
  exact wrong (hv ▸ live)

private def alone (pc : ℕ) : Program := List.replicate pc .halt ++ code pc

private theorem alone_placed (pc : ℕ) : Guest.Placed (alone pc) pc (code pc) := by
  intro i _
  simp [alone, List.getElem?_append_right
    (show (List.replicate pc (.halt : Instr)).length ≤ pc+i by simp)]

private theorem inside (path : run (alone s.pc) k s = PMF.pure t) (live : t.halted = false)
    (hj : j < k) (hz : z ∈ (run (alone s.pc) j s).support) :
    s.pc ≤ z.pc ∧ z.pc < s.pc + 262 := by
  obtain ⟨v,hv⟩ := (step (alone s.pc) z).support_nonempty
  have on := (before_return path live hj.le hz).1
  have after : v.halted = false := by
    apply (before_return path live (show j+1 ≤ k from hj) (z := v) ?_).1
    rw [run_add]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨z, hz, by rw [run_one]; exact hv⟩
  constructor
  · by_contra! early
    have stop : (alone s.pc)[z.pc]? = some .halt := by
      simp [alone, List.getElem?_append_left (l₂ := code s.pc)
        (by simpa using early : z.pc < (List.replicate s.pc (.halt : Instr)).length), early]
    rw [step_halt _ _ on stop] at hv
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hv
    cases after
  · by_contra! late
    have absent : (alone s.pc)[z.pc]? = none :=
      List.getElem?_eq_none (by simpa [alone, code_length] using late)
    simp only [FasterSVP.RAM.step, on, Bool.false_eq_true, ite_false, absent] at hv
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hv
    cases after

private theorem compare_host (path : run (alone s.pc) k s = PMF.pure t)
    (live : t.halted = false) (pl : Guest.Placed H s.pc (code s.pc)) (hj : j ≤ k) :
    run H j s = run (alone s.pc) j s := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [run_add, run_add, ih (by omega)]
    apply Flow.bind_on
    intro v hv
    obtain ⟨lo,hi⟩ := inside path live hj hv
    have fit : v.pc - s.pc < (code s.pc).length := by rw [code_length]; omega
    have fetch := (pl _ fit).trans (alone_placed s.pc _ fit).symm
    rw [Nat.add_sub_of_le lo] at fetch
    simp only [run_one, FasterSVP.RAM.step, fetch]

namespace Return

variable (r : Return H s t k src base w A B C)
include r

private theorem reference : ∃ v, run (alone s.pc) k s = PMF.pure v ∧ v.halted = false := by
  obtain ⟨v,_,_,live,spans⟩ := r.exactRun.steps s rfl
  have here := alone_placed s.pc
  rw [code_eq] at here
  exact ⟨v, (spans _ r.start here _ le_rfl).run, live r.start⟩

/-- Earlier and later caller code can both change without altering any
state, clock or branch at any prefix through the exact return. -/
theorem local_run (pl : Guest.Placed K s.pc (code s.pc)) (hj : j ≤ k) :
    run H j s = run K j s := by
  obtain ⟨_,path,live⟩ := r.reference
  exact (compare_host path live r.site hj).trans (compare_host path live pl hj).symm

theorem pc_at (hj : j < k) (hz : z ∈ (run H j s).support) :
    s.pc ≤ z.pc ∧ z.pc < s.pc + 262 := by
  obtain ⟨_,path,live⟩ := r.reference
  rw [compare_host path live r.site hj.le] at hz
  exact inside path live hj hz

theorem fetch_at (hj : j < k) (hz : z ∈ (run H j s).support) :
    ∃ i ∈ code s.pc, H[z.pc]? = some i := by
  obtain ⟨lo,hi⟩ := r.pc_at hj hz
  have fit : z.pc-s.pc < (code s.pc).length := by rw [code_length]; omega
  have fetch := r.site _ fit
  rw [Nat.add_sub_of_le lo, List.getElem?_eq_getElem fit] at fetch
  exact ⟨_, List.getElem_mem fit, fetch⟩

/-- Every smaller fuel also ends in one state, including the ghost clock
and peak, independently of any randomness in the surrounding program. -/
theorem pure_at (hj : j ≤ k) : ∃ v, run H j s = PMF.pure v := by
  induction j with
  | zero => exact ⟨s,rfl⟩
  | succ j ih =>
    obtain ⟨v,eq⟩ := ih (by omega)
    have mem : v ∈ (run H j s).support := by rw [eq, PMF.mem_support_pure_iff]
    have live := (before_return r.run_eq r.live (by omega) mem).1
    obtain ⟨i,found,fetch⟩ := r.fetch_at hj mem
    obtain ⟨running,det⟩ := no_coin found
    rw [run_add, eq, PMF.pure_bind, run_one]
    exact ⟨_, step_deterministic H v i live fetch running det⟩

/-- The first time the PC equals the continuation address is the actual
breakpoint, even if the given fuel allowance has considerable slack. -/
theorem first_entry (hj : j ≤ k) (hz : z ∈ (run H j s).support) :
    z.pc = s.pc + (code s.pc).length ↔ j = k := by
  rw [code_length]
  rcases hj.eq_or_lt with eq | lt
  · subst j
    rw [r.run_eq, PMF.mem_support_pure_iff] at hz
    exact iff_of_true (hz.symm ▸ r.next) rfl
  · exact iff_of_false (r.pc_at lt hz).2.ne lt.ne

end Return

#print axioms no_coin
#print axioms Return.local_run
#print axioms Return.pc_at
#print axioms Return.pure_at
#print axioms Return.first_entry

end CVPRelease.Dock
