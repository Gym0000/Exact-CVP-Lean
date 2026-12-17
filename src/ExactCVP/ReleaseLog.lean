import ExactCVP.ReleaseGuest
import ExactCVP.ReleaseLogRun

/-!
# Physical execution of the six-instruction log write

Use `logWrite_exec` for the complete contract, `run_logWrite` to rewrite a
six-step PMF, and `logWrite_then` to hand control to a placed continuation.
The contract concerns the old RAM directly. It needs neither a heap image
nor a width bound on the program, its registers, or the overwritten cells.
-/

namespace CVPRelease.Log

open LinftySVP.Algorithm CVPRelease.Guest
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

/-- Exact execution at the caller's PC. The instruction field specifies costs
on the supported pre-step memories, including the two indirect stores. -/
structure Execution (P : Program) (s : State) (F : ℕ) (xs : List ℕ)
    (m : Memory) (a : ℕ) (v : ℤ) (t : State) : Prop where
  entry : s.mem = m
  run_eq : run P 6 s = PMF.pure t
  pc : t.pc = s.pc + 6
  live : t.halted = false
  mem : t.mem = ((appendWrite F xs m a v).update 225 (slot F xs.length)).update 221
    (↑(xs.length + 1 : ℕ))
  stored : t.mem (data F a) = v
  logged : t.mem (slot F xs.length) = data F a
  regs : Regs F (xs.length + 1) t.mem
  ptr : t.mem 223 = data F a
  value : t.mem 224 = v
  scratch : t.mem 225 = slot F xs.length
  time : t.time = s.time + charge F xs.length a v
  time_le : t.time ≤ s.time + (141 + 5 * addressBits F + 6 * addressBits xs.length +
    2 * addressBits a + bits v)
  peak : t.peak = peakThrough s.peak (memoryAt F xs m a v) 6
  prefixes : ∀ k ≤ 6, run P k s = PMF.pure (prefixState F xs s a v k)
  instruction : ∀ (k : ℕ) (_ : k < 6), ∀ u ∈ (run P k s).support,
    u.halted = false ∧ P[u.pc]? = some logWrite[k] ∧
    StepSpec logWrite[k] u.mem (memoryAt F xs m a v (k + 1))
      (targets F xs.length a)[k] (charges F xs.length a v)[k]
  writePrefix : WritePrefix P s 6 (writes F xs.length a)
  outside : SameOutside (writes F xs.length a) m t.mem
  low : ∀ j < F, j ≠ 221 → j ≠ 225 → t.mem j = m j
  frame : Frame F m t.mem

variable {P : Program} {s t : State} {F a : ℕ} {xs : List ℕ} {m : Memory} {v : ℤ}

/-- The six instructions are fetched from the ambient program. All other
instructions, the old heap and scratch contents, and both counters are arbitrary. -/
theorem logWrite_exec (placed : Placed P s.pc logWrite) (live : s.halted = false)
    (hm : s.mem = m) (hF : 257 ≤ F) (regs : Regs F xs.length m)
    (ptr : m 223 = data F a) (value : m 224 = v) :
    Execution P s F xs m a v (finalState F xs s a v) := by
  subst m
  have path := run_logWrite placed live hF regs ptr value
  have pre := writePrefix_logWrite placed live hF regs ptr value
  have fr := pre.frame 6 le_rfl (finalState F xs s a v)
    (by rw [path, PMF.mem_support_pure_iff])
  have low := protected_low fr
  refine {
    entry := rfl
    run_eq := path
    pc := rfl
    live := rfl
    mem := rfl
    stored := ?_
    logged := ?_
    regs := ⟨(low 220 (by omega) (by decide) (by decide)).trans regs.1, ?_,
      (low 222 (by omega) (by decide) (by decide)).trans regs.2.2⟩
    ptr := (low 223 (by omega) (by decide) (by decide)).trans ptr
    value := (low 224 (by omega) (by decide) (by decide)).trans value
    scratch := ?_
    time := rfl
    time_le := Nat.add_le_add_left (charge_le F xs.length a v) s.time
    peak := rfl
    prefixes := run_prefix placed live hF regs ptr value
    instruction := ?_
    writePrefix := pre
    outside := fr
    low := low
    frame := guest_frame fr }
  · have hd : 257 ≤ data F a := by unfold data; omega
    simp [finalState, finalMemory, appendWrite, Finsupp.update_apply, data_slot_ne,
      show data F a ≠ 221 by omega, show data F a ≠ 225 by omega]
  · have hs : 257 ≤ slot F xs.length := by unfold slot; omega
    simp [finalState, finalMemory, appendWrite, Finsupp.update_apply,
      show slot F xs.length ≠ 221 by omega, show slot F xs.length ≠ 225 by omega]
  · simp [finalState, finalMemory, Finsupp.update_apply]
  · simp [finalState, finalMemory, Finsupp.update_apply]
  · intro k hk u hu
    rw [run_prefix placed live hF regs ptr value k hk.le, PMF.mem_support_pure_iff] at hu
    subst u
    exact ⟨rfl, fetch placed k hk, instruction_spec hF regs ptr value k hk⟩

namespace Execution

variable (h : Execution P s F xs m a v t)
include h

/-- The time increment of every supported step is exactly the cost of its
fetched opcode, and that cost is the corresponding entry of `charges`. -/
theorem step_charge {k : ℕ} (hk : k < 6) {u w : State} (hu : u ∈ (run P k s).support)
    {i : Instr} (found : P[u.pc]? = some i) (hw : w ∈ (step P u).support) :
    i.cost u.mem = (charges F xs.length a v)[k] ∧ w.time = u.time + i.cost u.mem := by
  obtain ⟨live, fetched, spec⟩ := h.instruction k hk u hu
  obtain rfl := Option.some.inj (found.symm.trans fetched)
  rw [spec.step live fetched, PMF.mem_support_pure_iff] at hw
  subst w
  exact ⟨spec.cost, by rw [spec.cost]; rfl⟩

/-- Total time expressed directly as the sum of the six real opcode costs
in the respective prefix states. -/
theorem time_cost :
    t.time = s.time + ∑ k : Fin 6, logWrite[k.val].cost (prefixState F xs s a v k.val).mem := by
  have prices : List.ofFn (fun k : Fin 6 =>
      logWrite[k.val].cost (prefixState F xs s a v k.val).mem) = charges F xs.length a v := by
    apply List.ext_getElem
    · simp
    intro k _ hlen
    have hk : k < 6 := hlen
    rw [List.getElem_ofFn]
    have hu : prefixState F xs s a v k ∈ (run P k s).support := by
      rw [h.prefixes k hk.le, PMF.mem_support_pure_iff]
    exact (h.instruction k hk _ hu).2.2.cost
  rw [h.time, charge, ← prices, List.sum_ofFn]

/-- A prefix is charged for precisely the instructions it has executed. -/
theorem prefix_time (k : ℕ) (hk : k ≤ 6) (u : State) (hu : u ∈ (run P k s).support) :
    u.time = s.time + ((charges F xs.length a v).take k).sum ∧
    u.time ≤ t.time ∧ u.time ≤ s.time + budget F xs.length a v := by
  rw [h.prefixes k hk, PMF.mem_support_pure_iff] at hu
  subst u
  have le : ((charges F xs.length a v).take k).sum ≤ charge F xs.length a v := by
    have add := Nat.le_add_right ((charges F xs.length a v).take k).sum
      ((charges F xs.length a v).drop k).sum
    rw [← List.sum_append, List.take_append_drop] at add
    exact add
  rw [h.time]
  exact ⟨rfl, Nat.add_le_add_left le _, Nat.add_le_add_left (le.trans (charge_le ..)) _⟩

/-- No store escapes the four-cell footprint, even transiently. -/
theorem prefix_frame (k : ℕ) (hk : k ≤ 6) (u : State) (hu : u ∈ (run P k s).support) :
    SameOutside (writes F xs.length a) m u.mem ∧ Frame F m u.mem := by
  have fr := h.writePrefix.frame k hk u hu
  rw [h.entry] at fr
  exact ⟨fr, guest_frame fr⟩

/-- The continuation may have any output type and may itself be randomized. -/
theorem bind {α : Type*} (next : State → PMF α) : (run P 6 s).bind next = next t := by
  rw [h.run_eq, PMF.pure_bind]

/-- Remaining fuel executes in the original program at the exact return state. -/
theorem continue_run (fuel : ℕ) : run P (6 + fuel) s = run P fuel t := by
  rw [run_add]
  exact h.bind (run P fuel)

/-- A continuation's write set composes with this macro's actual write prefix. -/
theorem continue_prefix {fuel : ℕ} {E : Finset ℕ} (rest : WritePrefix P t fuel E) :
    WritePrefix P s (6 + fuel) (writes F xs.length a ∪ E) := by
  intro k hk u hu live i found d hit
  by_cases early : k < 6
  · exact Finset.mem_union_left _ (h.writePrefix k early u hu live i found d hit)
  · rw [show k = 6 + (k - 6) by omega, h.continue_run] at hu
    exact Finset.mem_union_right _ (rest (k - 6) (by omega) u hu live i found d hit)

end Execution

/-- Direct rewriting rule for any additional fuel, with no assumption on the
code following the macro. This also applies when the return PC is out of range. -/
theorem logWrite_continue (placed : Placed P s.pc logWrite) (live : s.halted = false)
    (hF : 257 ≤ F) (regs : Regs F xs.length s.mem)
    (ptr : s.mem 223 = data F a) (value : s.mem 224 = v) (fuel : ℕ) :
    run P (6 + fuel) s = run P fuel (finalState F xs s a v) :=
  (logWrite_exec placed live rfl hF regs ptr value).continue_run fuel

/-- Separate adjacent segments while keeping their absolute program counters. -/
theorem split_placed {pc : ℕ} {first rest : Program} (h : Placed P pc (first ++ rest)) :
    Placed P pc first ∧ Placed P (pc + first.length) rest := by
  constructor
  · intro i hi
    rw [h i (by simp; omega), List.getElem?_append_left hi]
  · intro i hi
    rw [Nat.add_assoc, h _ (by simp [hi]), List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left]

/-- Hand a placed suffix its entry PC and the full macro postcondition.
The caller can choose any predicate on the resulting distribution. -/
theorem logWrite_then {rest : Program} (placed : Placed P s.pc (logWrite ++ rest))
    (live : s.halted = false) (hm : s.mem = m) (hF : 257 ≤ F) (regs : Regs F xs.length m)
    (ptr : m 223 = data F a) (value : m 224 = v)
    {fuel : ℕ} {post : PMF State → Prop}
    (next : ∀ u, Execution P s F xs m a v u → Placed P u.pc rest → post (run P fuel u)) :
    post (run P (6 + fuel) s) := by
  obtain ⟨first, tail⟩ := split_placed placed
  have h := logWrite_exec first live hm hF regs ptr value
  rw [h.continue_run]
  exact next _ h (by rw [h.pc]; exact tail)

end CVPRelease.Log
