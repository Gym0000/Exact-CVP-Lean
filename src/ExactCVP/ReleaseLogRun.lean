import ExactCVP.ReleaseLogTrace

/-!
# Prefixes of the placed log-write program

The state at each offset includes the caller's accumulated time and peak.
The initial peak is taken literally, even when it is below current space.
-/

namespace CVPRelease.Log

open LinftySVP.Algorithm CVPRelease.Guest
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

noncomputable section

/-- The maximum of the entry peak and the spaces charged by the first k steps. -/
def peakThrough (initial : ℕ) (mem : ℕ → Memory) : ℕ → ℕ
  | 0 => initial
  | k + 1 => max (peakThrough initial mem k) (space (mem (k + 1)))

/-- Exact state at offsets 0 through 6 of a live invocation. -/
def prefixState (F : ℕ) (xs : List ℕ) (s : State) (a : ℕ) (v : ℤ) (k : ℕ) : State where
  pc := s.pc + k
  mem := memoryAt F xs s.mem a v k
  halted := false
  time := s.time + ((charges F xs.length a v).take k).sum
  peak := peakThrough s.peak (memoryAt F xs s.mem a v) k

/-- The return state, including the exact peak over the intermediate memories. -/
def finalState (F : ℕ) (xs : List ℕ) (s : State) (a : ℕ) (v : ℤ) : State where
  pc := s.pc + 6
  mem := finalMemory F xs s.mem a v
  halted := false
  time := s.time + charge F xs.length a v
  peak := peakThrough s.peak (memoryAt F xs s.mem a v) 6

theorem prefix_zero (F : ℕ) (xs : List ℕ) (s : State) (a : ℕ) (v : ℤ)
    (live : s.halted = false) : prefixState F xs s a v 0 = s := by
  unfold prefixState
  rw [← live]
  rfl

theorem prefix_six (F : ℕ) (xs : List ℕ) (s : State) (a : ℕ) (v : ℤ) :
    prefixState F xs s a v 6 = finalState F xs s a v := rfl

variable {P : Program} {s : State} {F a : ℕ} {xs : List ℕ} {v : ℤ}

theorem fetch (placed : Placed P s.pc logWrite) (k : ℕ) (hk : k < 6) :
    P[s.pc + k]? = some logWrite[k] := by
  rw [placed k hk, List.getElem?_eq_getElem hk]

/-- A specified opcode advances the real machine, including both counters. -/
theorem StepSpec.step {i : Instr} {u : Memory} {d c : ℕ}
    (spec : StepSpec i s.mem u d c) (live : s.halted = false)
    (found : P[s.pc]? = some i) :
    step P s = PMF.pure (s.advance c (s.pc + 1) u false) := by
  rw [step_deterministic P s i live found spec.active spec.deterministic]
  simp only [deterministicState, instructionCost, spec.cost, spec.exec]

/-- Single-step law from any specified prefix, with no restriction on the PC. -/
theorem step_prefix (placed : Placed P s.pc logWrite)
    (hF : 257 ≤ F) (regs : Regs F xs.length s.mem)
    (ptr : s.mem 223 = data F a) (value : s.mem 224 = v) (k : ℕ) (hk : k < 6) :
    step P (prefixState F xs s a v k) = PMF.pure (prefixState F xs s a v (k + 1)) := by
  have spec := instruction_spec hF regs ptr value k hk
  have hs := StepSpec.step (s := prefixState F xs s a v k) spec rfl (fetch placed k hk)
  rw [hs]
  have hlen : k < (charges F xs.length a v).length := hk
  simp only [FasterSVP.RAM.State.advance, prefixState, peakThrough,
    List.take_succ_eq_append_getElem hlen, List.sum_append, List.sum_singleton, Nat.add_assoc]
  rfl

/-- Every prefix has a singleton distribution, including the empty prefix. -/
theorem run_prefix (placed : Placed P s.pc logWrite) (live : s.halted = false)
    (hF : 257 ≤ F) (regs : Regs F xs.length s.mem)
    (ptr : s.mem 223 = data F a) (value : s.mem 224 = v) (k : ℕ) (hk : k ≤ 6) :
    run P k s = PMF.pure (prefixState F xs s a v k) := by
  induction k with
  | zero => rw [prefix_zero _ _ _ _ _ live]; rfl
  | succ k ih =>
    rw [run_add, ih (by omega), PMF.pure_bind, run_one]
    exact step_prefix placed hF regs ptr value k hk

/-- The deterministic PMF after the six actual instructions. -/
theorem run_logWrite (placed : Placed P s.pc logWrite) (live : s.halted = false)
    (hF : 257 ≤ F) (regs : Regs F xs.length s.mem)
    (ptr : s.mem 223 = data F a) (value : s.mem 224 = v) :
    run P 6 s = PMF.pure (finalState F xs s a v) :=
  run_prefix placed live hF regs ptr value 6 le_rfl

/-- Identification and full instruction specification for any actually
supported pre-step state and the instruction fetched there. -/
theorem executed_instruction (placed : Placed P s.pc logWrite) (live : s.halted = false)
    (hF : 257 ≤ F) (regs : Regs F xs.length s.mem)
    (ptr : s.mem 223 = data F a) (value : s.mem 224 = v)
    {k : ℕ} (hk : k < 6) {u : State} (hu : u ∈ (run P k s).support)
    {i : Instr} (found : P[u.pc]? = some i) :
    i = logWrite[k] ∧ StepSpec i u.mem (memoryAt F xs s.mem a v (k + 1))
      (targets F xs.length a)[k] (charges F xs.length a v)[k] := by
  rw [run_prefix placed live hF regs ptr value k hk.le, PMF.mem_support_pure_iff] at hu
  subst u
  have hi : i = logWrite[k] := Option.some.inj (found.symm.trans (fetch placed k hk))
  subst i
  exact ⟨rfl, instruction_spec hF regs ptr value k hk⟩

/-- The real write prefix, accounting for both indirect targets. -/
theorem writePrefix_logWrite (placed : Placed P s.pc logWrite) (live : s.halted = false)
    (hF : 257 ≤ F) (regs : Regs F xs.length s.mem)
    (ptr : s.mem 223 = data F a) (value : s.mem 224 = v) :
    WritePrefix P s 6 (writes F xs.length a) := by
  intro k hk u hu _ i found d hit
  have spec := (executed_instruction placed live hF regs ptr value hk hu found).2
  rw [spec.target] at hit
  obtain rfl := Option.some.inj hit
  exact targets_mem.mp (List.getElem_mem _)

/-- Below the heap, only the counter and the scratch register may change. -/
theorem protected_low {n : ℕ} {m u : Memory}
    (fr : SameOutside (writes F n a) m u)
    (j : ℕ) (hj : j < F) (counter : j ≠ 221) (scratch : j ≠ 225) : u j = m j := by
  apply fr
  simp only [writes, Finset.mem_insert, Finset.mem_singleton, data, slot]
  omega

theorem guest_frame {n : ℕ} {m u : Memory}
    (fr : SameOutside (writes F n a) m u) : Frame F m u := by
  intro j hj away
  exact protected_low fr j hj (by omega) (by omega)

/-- Protection applies to every supported prefix, even in the middle of
the three scratch writes. -/
theorem frame_prefix (placed : Placed P s.pc logWrite) (live : s.halted = false)
    (hF : 257 ≤ F) (regs : Regs F xs.length s.mem)
    (ptr : s.mem 223 = data F a) (value : s.mem 224 = v)
    (k : ℕ) (hk : k ≤ 6) (u : State) (hu : u ∈ (run P k s).support) :
    SameOutside (writes F xs.length a) s.mem u.mem ∧ Frame F s.mem u.mem := by
  have fr := (writePrefix_logWrite placed live hF regs ptr value).frame k hk u hu
  exact ⟨fr, guest_frame fr⟩

end

end CVPRelease.Log
