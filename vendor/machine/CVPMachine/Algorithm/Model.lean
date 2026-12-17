-- Adapted for the Lean 4.36 module system. See NOTICE.md.
module

public import CVPMachine.CostModel.RAMLemmas

@[expose] public section

/-!
# The charged machine model for the infinity-SVP algorithm

This module fixes the existing, deep-embedded `CVPMachine.RAM` as the algorithm
model. A program is finite instruction text, not an arbitrary Lean function or
an opaque probability distribution with a chosen tick count. Integer arithmetic,
indirect access and independent fair bits have exactly the costs defined there.

This is a **log-cost sparse RAM**, not a claimed word-RAM refinement. Memory is
the finite set of nonzero integer cells; writing zero erases a cell. Addresses
and values contribute their bit lengths. Time and peak counters are semantic
ghost metadata, not freely writable program registers. The fixed program text
and program counter are not included in `space`. All algorithm data that must
remain live (input, returned output, suspended lists, tables, counters, IDs,
random buffers and temporaries) must be represented in `mem`. In particular an
observation map below is not an instruction that computes its result for free.

`RunSpec.seq` composes *execution intervals of the same program*, retaining its
actual program counter and memory. It is not a program linker. The bounded-loop
rule likewise analyzes actual bounded runs; it does not compile a Lean loop.
External standard algorithms must supply real program text and correctness and
resource certificates, such as `ProgramCertificate`, before use in the final
algorithm. This module adds no oracle or arbitrary pure-computation primitive.
-/

noncomputable section

namespace CVPMachine.Algorithm

abbrev Memory := ℕ →₀ ℤ
abbrev Program := CVPMachine.RAM.Program
abbrev State := CVPMachine.RAM.State
abbrev Instr := CVPMachine.RAM.Instr

abbrev step := CVPMachine.RAM.step
abbrev run := CVPMachine.RAM.run
abbrev init := CVPMachine.RAM.init
abbrev space := CVPMachine.RAM.space
abbrev bits := CVPMachine.RAM.bits
abbrev addressBits := CVPMachine.RAM.bitsN
abbrev instructionCost := CVPMachine.RAM.Instr.cost
abbrev coin := CVPMachine.RAM.coin

/-- The current memory is included in the recorded peak. Arbitrary ghost
counter values are not assumed to satisfy this invariant. -/
def WellFormed (s : State) : Prop := space s.mem ≤ s.peak

theorem run_zero (P : Program) (s : State) : run P 0 s = PMF.pure s := rfl

theorem run_one (P : Program) (s : State) : run P 1 s = step P s := by
  simp [CVPMachine.RAM.run]

theorem run_add (P : Program) (a b : ℕ) (s : State) :
    run P (a + b) s = (run P a s).bind (run P b) :=
  CVPMachine.RAM.run_add P a b s

/-- A concrete finite path through actual possible instruction outcomes. -/
inductive Execution (P : Program) : ℕ → State → State → Prop
  | refl (s : State) : Execution P 0 s s
  | cons {fuel : ℕ} {s u t : State} (first : u ∈ (step P s).support)
      (rest : Execution P fuel u t) : Execution P (fuel + 1) s t

/-- Support-wise bounds cover every finite possible instruction path. -/
theorem mem_support_run_iff_execution (P : Program) (fuel : ℕ) (s t : State) :
    t ∈ (run P fuel s).support ↔ Execution P fuel s t := by
  induction fuel generalizing s t with
  | zero =>
      constructor
      · intro h
        have heq : t = s := by simpa only [run_zero, PMF.mem_support_pure_iff] using h
        subst t
        exact .refl s
      · intro h
        cases h
        simp [run_zero]
  | succ fuel ih =>
      constructor
      · intro h
        obtain ⟨u, hu, ht⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
        exact .cons hu ((ih u t).mp ht)
      · intro h
        cases h with
        | cons hu ht =>
            exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨_, hu, (ih _ _).mpr ht⟩

namespace RunSpec

end RunSpec

theorem step_halted (P : Program) (s : State) (h : s.halted = true) :
    step P s = PMF.pure s := CVPMachine.RAM.step_halted P s h

theorem run_halted (P : Program) (fuel : ℕ) (s : State) (h : s.halted = true) :
    run P fuel s = PMF.pure s := CVPMachine.RAM.run_halted P fuel s h

theorem run_add_fuel_of_halted (P : Program) (fuel extra : ℕ) (s : State)
    (h : ∀ t ∈ (run P fuel s).support, t.halted = true) :
    run P (fuel + extra) s = run P fuel s :=
  CVPMachine.RAM.run_mono_halted P fuel extra s h

/-- After all executions halt, the output law is independent of further fuel. -/
theorem run_fuel_independent (P : Program) {fuel fuel' : ℕ} (s : State)
    (hfuel : fuel ≤ fuel')
    (h : ∀ t ∈ (run P fuel s).support, t.halted = true) :
    run P fuel' s = run P fuel s := by
  simpa only [Nat.add_sub_of_le hfuel] using
    run_add_fuel_of_halted P fuel (fuel' - fuel) s h

theorem run_resources_mono (P : Program) (fuel : ℕ) (s t : State)
    (h : t ∈ (run P fuel s).support) : s.time ≤ t.time ∧ s.peak ≤ t.peak :=
  CVPMachine.RAM.run_mono P fuel s t h

theorem init_wellFormed (m : Memory) : WellFormed (init m) := le_rfl

theorem advance_wellFormed (s : State) (charge pc : ℕ) (m : Memory) (halted : Bool) :
    WellFormed (s.advance charge pc m halted) := le_max_right _ _

theorem step_wellFormed (P : Program) (s t : State) (hs : WellFormed s)
    (ht : t ∈ (step P s).support) : WellFormed t := by
  unfold step CVPMachine.RAM.step at ht
  split at ht
  · simp only [PMF.mem_support_pure_iff] at ht
    subst t
    exact hs
  · split at ht
    · simp only [PMF.mem_support_pure_iff] at ht
      subst t
      exact hs
    · simp only [PMF.mem_support_pure_iff] at ht
      subst t
      exact advance_wellFormed _ _ _ _ _
    · obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
      exact advance_wellFormed _ _ _ _ _
    · simp only [PMF.mem_support_pure_iff] at ht
      subst t
      exact advance_wellFormed _ _ _ _ _

/-! ## Concrete writes, sparse allocation, erasure and fair-bit calls -/

/-- Releasing a cell is the actual charged write of zero, not a ghost action. -/
theorem update_zero_eq_erase (m : Memory) (address : ℕ) :
    m.update address 0 = m.erase address := (Finsupp.erase_eq_update_zero m address).symm

theorem space_erase_le (m : Memory) (address : ℕ) :
    space (m.erase address) ≤ space m := by
  classical
  unfold space CVPMachine.RAM.space Finsupp.sum
  rw [Finsupp.support_erase]
  calc
    ∑ a ∈ m.support.erase address,
        (CVPMachine.RAM.bitsN a + CVPMachine.RAM.bits ((m.erase address) a) + 1) =
      ∑ a ∈ m.support.erase address,
        (CVPMachine.RAM.bitsN a + CVPMachine.RAM.bits (m a) + 1) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finsupp.erase_ne (Finset.mem_erase.mp ha).1]
    _ ≤ ∑ a ∈ m.support,
        (CVPMachine.RAM.bitsN a + CVPMachine.RAM.bits (m a) + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (by intros; omega)

theorem space_update_zero_le (m : Memory) (address : ℕ) :
    space (m.update address 0) ≤ space m := by
  rw [update_zero_eq_erase]
  exact space_erase_le m address

/-- A write can add at most one charged address/value cell. The exact old cell
is overwritten, so this bound is deliberately conservative. -/
theorem space_update_le (m : Memory) (address : ℕ) (value : ℤ) :
    space (m.update address value) ≤ space m + addressBits address + bits value + 1 := by
  classical
  by_cases hv : value = 0
  · subst value
    exact (space_update_zero_le m address).trans (by omega)
  · have hsupport : (m.update address value).support =
        insert address (m.support.erase address) := by
      rw [Finsupp.support_update_ne_zero m address hv]
      simp
    have hsum : space (m.update address value) =
        (addressBits address + bits value + 1) + space (m.erase address) := by
      unfold space CVPMachine.RAM.space Finsupp.sum
      rw [hsupport, Finset.sum_insert (by simp), Finsupp.support_erase]
      simp only [Finsupp.update_apply]
      congr 1
      apply Finset.sum_congr rfl
      intro a ha
      simp only [ite_eq_right (Finset.mem_erase.mp ha).1,
        Finsupp.erase_ne (Finset.mem_erase.mp ha).1]
    rw [hsum]
    have h := space_erase_le m address
    omega

/-- Exact state reached by a constant write, including its instruction charge. -/
def constState (s : State) (address : ℕ) (value : ℤ) : State :=
  s.advance (1 + addressBits address + bits value) (s.pc + 1)
    (s.mem.update address value) false

theorem step_const (P : Program) (s : State) (address : ℕ) (value : ℤ)
    (hrunning : s.halted = false) (hpc : P[s.pc]? = some (.const address value)) :
    step P s = PMF.pure (constState s address value) := by
  simp [CVPMachine.RAM.step, hrunning, hpc, CVPMachine.RAM.Instr.exec,
    CVPMachine.RAM.Instr.cost, constState]

theorem step_halt (P : Program) (s : State)
    (hrunning : s.halted = false) (hpc : P[s.pc]? = some .halt) :
    step P s = PMF.pure (s.advance 1 s.pc s.mem true) := by
  simp [CVPMachine.RAM.step, hrunning, hpc, CVPMachine.RAM.Instr.cost]

/-- The exact state transformer for a non-random, non-halting instruction from
the fixed instruction set. There is no argument for an arbitrary Lean function. -/
def deterministicState (s : State) (i : Instr) : State :=
  let next := i.exec s.pc s.mem
  s.advance (instructionCost s.mem i) next.1 next.2 false

theorem step_deterministic (P : Program) (s : State) (i : Instr)
    (hrunning : s.halted = false) (hpc : P[s.pc]? = some i)
    (hhalt : i ≠ .halt) (hrandom : ∀ address, i ≠ .randBit address) :
    step P s = PMF.pure (deterministicState s i) := by
  cases i <;> simp_all [step, CVPMachine.RAM.step, deterministicState]

/-! ## Observational output distributions -/

end CVPMachine.Algorithm
