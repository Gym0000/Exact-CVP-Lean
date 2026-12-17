import ExactCVP.ReleaseTransportAccess

/-!
# Exact accounting along the deterministic execution

The observer below reads the instruction from the host at each supported
state. It is used only to state the sum of charges. No observer or clock
bound is supplied to the executable text.
-/

namespace CVPRelease.Transport

open LinftySVP.Algorithm (Program Instr State run run_add run_one deterministicState
  step_deterministic instructionCost space)
open Spec (Coeff)

variable {n L w base src dst j : ℕ} {U : Tiny.Change n} {z : Coeff n}
  {H : Program} {s t v : State}

/-- A static check on the final relocated instructions, including unreached
branches. Neither halt nor randomness occurs anywhere in the fragment. -/
theorem instruction_set (pc : ℕ) (op : Instr) (mem : op ∈ program pc) :
    op ≠ .halt ∧ ∀ a, op ≠ .randBit a := by
  let ok : Instr → Bool
    | .halt | .randBit _ => false
    | _ => true
  have all : (program pc).all ok = true := rfl
  have good := List.all_eq_true.mp all op mem
  constructor
  · rintro rfl
    contradiction
  · rintro a rfl
    contradiction

theorem no_halt (pc : ℕ) : .halt ∉ program pc := fun mem =>
  (instruction_set pc _ mem).1 rfl

/-- The actual bit charge at the PC. The absent-instruction case is excluded
on the entire execution by `Return.step_at`. -/
noncomputable def fee (H : Program) (v : State) : ℕ :=
  ((H[v.pc]?).map (instructionCost v.mem)).getD 0

namespace Return

variable (r : Return H s t L w base src dst U z)
include r

theorem step_at (hj : j < ticks n) (hv : v ∈ (run H j s).support) :
    ∃ op ∈ program s.pc, H[v.pc]? = some op ∧
      run H 1 v = PMF.pure (deterministicState v op) := by
  obtain ⟨_, path, _⟩ := exact_run r.entry
  obtain ⟨op, inside, found⟩ := MatVec.fetch_local path rfl r.running r.here j hj v hv
  obtain ⟨go, det⟩ := instruction_set s.pc op inside
  exact ⟨op, inside, found, (run_one H v).trans
    (step_deterministic H v op (r.counters_at hj.le hv).1 found go det)⟩

/-- Each supported prefix is a singleton distribution, even if the host
has random instructions immediately before and after the fragment. -/
theorem deterministic_at (hj : j ≤ ticks n) (hv : v ∈ (run H j s).support) :
    run H j s = PMF.pure v := by
  induction j generalizing v with
  | zero =>
    obtain rfl : v = s := (PMF.mem_support_pure_iff ..).mp hv
    rfl
  | succ j ih =>
    rw [run_add, PMF.mem_support_bind_iff] at hv
    obtain ⟨u, hu, hv⟩ := hv
    obtain ⟨_, _, _, step⟩ := r.step_at hj hu
    rw [step, PMF.mem_support_pure_iff] at hv
    rw [run_add, ih (Nat.le_of_succ_le hj) hu, PMF.pure_bind, step, hv]

/-- Holds simultaneously for every prefix. Each nonempty prefix adds the
real opcode cost and records the sparse space *after* its last instruction. -/
theorem accounting (σ : ℕ → State) (mem : ∀ i, σ i ∈ (run H i s).support)
    (hj : j ≤ ticks n) :
    (σ j).time = s.time + ∑ i ∈ Finset.range j, fee H (σ i) ∧
    (σ j).peak = max s.peak ((Finset.range j).sup fun i => space (σ (i+1)).mem) ∧
    s.time + j ≤ (σ j).time := by
  induction j with
  | zero =>
    have start : σ 0 = s := (PMF.mem_support_pure_iff ..).mp (mem 0)
    simp [start]
  | succ j ih =>
    obtain ⟨clock, high, lower⟩ := ih (Nat.le_of_succ_le hj)
    obtain ⟨op, _, fetch, step⟩ := r.step_at hj (mem j)
    have next := mem (j+1)
    rw [run_add, r.deterministic_at (Nat.le_of_succ_le hj) (mem j),
      PMF.pure_bind, step, PMF.mem_support_pure_iff] at next
    have tick : (σ (j+1)).time = (σ j).time + instructionCost (σ j).mem op := by
      rw [next]
      rfl
    have peak : (σ (j+1)).peak = max (σ j).peak (space (σ (j+1)).mem) := by
      rw [next]
      rfl
    have price : fee H (σ j) = instructionCost (σ j).mem op := by
      rw [fee, fetch]
      rfl
    have pos : 0 < instructionCost (σ j).mem op := by
      cases op <;> simp only [instructionCost, FasterSVP.RAM.Instr.cost] <;> omega
    refine ⟨?_, ?_, by omega⟩
    · rw [Finset.sum_range_succ, price, tick, clock, Nat.add_assoc]
    · rw [peak, high, Finset.range_add_one, Finset.sup_insert]
      rw [max_assoc]
      exact congrArg (max s.peak) (max_comm _ _)

/-- One history realizes every prefix and the two exact counter formulas
at the live exit. The history is existential proof data only. -/
theorem clock :
    ∃ σ : ℕ → State, σ 0 = s ∧ σ (ticks n) = t ∧
      (∀ j ≤ ticks n, run H j s = PMF.pure (σ j)) ∧
      t.time = s.time + ∑ j ∈ Finset.range (ticks n), fee H (σ j) ∧
      t.peak = max s.peak ((Finset.range (ticks n)).sup fun j => space (σ (j+1)).mem) ∧
      ticks n ≤ t.time - s.time ∧ t.time - s.time ≤ overhead L w dst.size s.pc.size := by
  choose σ mem using fun j => (run H j s).support_nonempty
  have start : σ 0 = s := (PMF.mem_support_pure_iff ..).mp (mem 0)
  have stop := mem (ticks n)
  rw [r.run_eq, PMF.mem_support_pure_iff] at stop
  have facts := r.accounting σ mem (j := ticks n) le_rfl
  rw [stop] at facts
  exact ⟨σ, start, stop, fun j hj => r.deterministic_at hj (mem j), facts.1, facts.2.1,
    by have := facts.2.2; omega, r.elapsed.2⟩

end Return

#print axioms instruction_set
#print axioms Return.step_at
#print axioms Return.deterministic_at
#print axioms Return.accounting
#print axioms Return.clock

end CVPRelease.Transport
