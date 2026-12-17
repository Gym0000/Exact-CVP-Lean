-- Adapted for the Lean 4.36 module system. See NOTICE.md.
module

public import CVPMachine.CostModel.RAM

@[expose] public section

/-!
# Layer-B RAM semantics and toy programs

## Modelling notes
These are auxiliary statements about the embedded RAM, not numbered paper lemmas.
Memory and costs are exactly those of `RAM.lean`. In particular the coin program
costs two units (the specification's suggested three is corrected by evaluation).
-/

noncomputable section
namespace CVPMachine.RAM

/-- A halted state is absorbing for one step. -/
theorem step_halted (P : Program) (s : State) (h : s.halted) :
    step P s = PMF.pure s := by simp [step, h]

/-- A halted state is absorbing for any amount of fuel. -/
theorem run_halted (P : Program) (k : ℕ) (s : State) (h : s.halted) :
    run P k s = PMF.pure s := by
  induction k with
  | zero => rfl
  | succ k ih => simp [run, step_halted P s h, ih]

/-- Running with added fuel is sequential composition of runs. -/
theorem run_add (P : Program) (a b : ℕ) (s : State) :
    run P (a + b) s = (run P a s).bind (run P b) := by
  induction a generalizing s with
  | zero => simp [run]
  | succ a ih =>
    simp only [Nat.succ_add, run, PMF.bind_bind]
    congr 1
    funext u
    exact ih u

/-- Every single-step outcome has nondecreasing time and peak space. -/
theorem step_mono (P : Program) (s t : State) (h : t ∈ (step P s).support) :
    s.time ≤ t.time ∧ s.peak ≤ t.peak := by
  unfold step at h
  split at h
  · simp only [PMF.mem_support_pure_iff] at h
    subst t
    exact ⟨le_rfl, le_rfl⟩
  · split at h
    · simp only [PMF.mem_support_pure_iff] at h
      subst t
      exact ⟨le_rfl, le_rfl⟩
    · simp only [PMF.mem_support_pure_iff] at h
      subst t
      exact ⟨Nat.le_add_right _ _, le_max_left _ _⟩
    · obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      exact ⟨Nat.le_add_right _ _, le_max_left _ _⟩
    · simp only [PMF.mem_support_pure_iff] at h
      subst t
      exact ⟨Nat.le_add_right _ _, le_max_left _ _⟩

/-- Every supported run outcome has nondecreasing resource counters. -/
theorem run_mono (P : Program) (k : ℕ) (s t : State)
    (h : t ∈ (run P k s).support) : s.time ≤ t.time ∧ s.peak ≤ t.peak := by
  induction k generalizing s t with
  | zero =>
    simp only [run, PMF.mem_support_pure_iff] at h
    subst t
    exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    obtain ⟨u, hu, ht⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    exact ⟨(step_mono P s u hu).1.trans (ih u t ht).1,
      (step_mono P s u hu).2.trans (ih u t ht).2⟩

/-- Time never decreases on the support of a run. -/
theorem run_time_mono (P : Program) (k : ℕ) (s t : State)
    (h : t ∈ (run P k s).support) : s.time ≤ t.time := (run_mono P k s t h).1

/-- Once every supported state is halted, additional fuel has no effect. -/
theorem run_mono_halted (P : Program) (k j : ℕ) (s : State)
    (h : ∀ t ∈ (run P k s).support, t.halted) :
    run P (k + j) s = run P k s := by
  rw [run_add]
  calc
    (run P k s).bind (run P j) = (run P k s).bind PMF.pure := ?_
    _ = run P k s := PMF.bind_pure _
  · apply PMF.ext
    intro t
    simp only [PMF.bind_apply]
    apply tsum_congr
    intro u
    by_cases hu : u ∈ (run P k s).support
    · rw [run_halted P j u (h u hu)]
    · have hz : run P k s u = 0 := by simpa [PMF.mem_support_iff] using hu
      simp [hz]

end CVPMachine.RAM
