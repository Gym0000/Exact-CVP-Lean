module

public import CVP.TreeInventory
public import CVP.LabelBudget
public import CVPBase.RAM.Compat
import Mathlib.Tactic.Linarith

/-!
# Uniform CVP budgets and their use on the sparse log-cost machine

The numerical theorem chooses a single integer schedule for every pair
of strictly improving exponents. The machine application takes an actual
halting and time proof for the chosen program. Enlarging observation fuel
preserves the whole final distribution, including failed attempts.
-/

@[expose] public section
namespace CVP.Parameters

/-- The extra power pays for routes, root caps and projected repetitions. -/
def totalCost (c : Schedule) (grids reps overhead : Cost) (n L : ℕ) :=
  budget c n (grids n L) (reps n L) (2^extra n * overhead n L)

def withSpace (f : Cost) (n L : ℕ) := 3*(L+1)^2 + (f n L + f n L)

variable {c : Schedule} {ρ δ : ℝ} {grids reps overhead : Cost}

theorem Fits.alpha_lt_one (h : Fits c ρ δ) : alpha c < 1 := by
  obtain ⟨u,v⟩ := h.margins.order
  linarith only [u,v,h.gamma_bounds.2]

theorem Fits.cost_rate (h : Fits c ρ δ)
    (hg : HasRate grids 0) (hr : HasRate reps 0) (hu : HasRate overhead 0) :
    HasRate (totalCost c grids reps overhead) (1-alpha c) := by
  have hp := extra_rate.mul hu
  rw [zero_add] at hp
  exact h.schedule_rate hg hr hp

theorem HasRate.space {f : Cost} {r : ℝ} (h : HasRate f r) (hr : 0 ≤ r) :
    HasRate (withSpace f) r := by
  have i : HasRate (fun _ L => 3 * (L+1)^2) 0 := HasRate.poly 3 2 (fun _ _ => le_rfl)
  exact (i.raise hr).add (h.add h)

/-- The integer schedule and strict saving precede the overhead witnesses.
The polynomial degree is fixed before the arbitrary asymptotic slack.
This statement concerns budgets, without quantification over solvers. -/
theorem feasible {ρ δ : ℝ} (hρ : ρ < 1) (hδ : 0 < δ) :
    ∃ c : Schedule, Fits c ρ δ ∧ Margins c ρ δ ∧ 0 < alpha c ∧ alpha c < 1 ∧
      (∀ n ≥ cutoff c, Large c n) ∧
      ∀ (g r u : Cost), HasRate g 0 → HasRate r 0 → HasRate u 0 →
        ∃ k : ℕ, ∀ η : ℚ, 0 < η → ∃ C : ℕ, 0 < C ∧ ∀ n L,
          withSpace (totalCost c g r u) n L ≤
            ⌈(C:ℝ) * expTwo ((1-alpha c+(η:ℝ))*n) * ((L:ℝ)+1)^k⌉₊ := by
  obtain ⟨c,h⟩ := exists_schedule hρ hδ
  exact ⟨c,h,h.margins,h.margins.saving,h.alpha_lt_one,fun _ => h.large,
    fun _ _ _ hg hr hu =>
      ((h.cost_rate hg hr hu).space (sub_nonneg.mpr h.alpha_lt_one.le)).uniform⟩

open CVPMachine.Algorithm

/-- Both time and peak are proved on every supported path in the same
execution, with its input storage charged. No program transformation. -/
theorem lift_execution (P : Program) (x : List Bool) (legal : Memory → Prop)
    {t T : ℕ} (hb : 3 * (x.length+1)^2 + (t+t) ≤ T)
    (halt : ∀ s ∈ (execute P x t).support, s.halted = true ∧ s.time ≤ t ∧ legal s.mem) :
    EveryExecution P x T T T legal ∧ execute P x T = execute P x t := by
  have law : execute P x T = execute P x t :=
    run_fuel_independent P (init (loadBits x)) (by omega) fun s h => (halt s h).1
  refine ⟨?_,law⟩
  intro s hs
  rw [law] at hs
  obtain ⟨stop,time,space',ok⟩ := everyExecution_of_halt_legal_time P x t t legal halt s hs
  have input := space_loadBits_le x
  exact ⟨stop, by omega, by omega, ok⟩

/-- The application must still supply halting, legality and actual time
for its fixed program, on *all* paths, including the small-rank branch. -/
theorem Fits.charged (h : Fits c ρ δ)
    (hg : HasRate grids 0) (hr : HasRate reps 0) (hu : HasRate overhead 0)
    (P : Program) :
    ∃ k : ℕ, ∀ η : ℚ, 0 < η → ∃ C : ℕ, 0 < C ∧ ∀ (n : ℕ) (x : List Bool)
      (legal : Memory → Prop),
      let t := totalCost c grids reps overhead n x.length
      let T := ⌈(C:ℝ) * expTwo ((1-alpha c+(η:ℝ))*n) * ((x.length:ℝ)+1)^k⌉₊
      (∀ s ∈ (execute P x t).support, s.halted = true ∧ s.time ≤ t ∧ legal s.mem) →
      EveryExecution P x T T T legal ∧ execute P x T = execute P x t := by
  obtain ⟨k,hk⟩ := ((h.cost_rate hg hr hu).space (sub_nonneg.mpr h.alpha_lt_one.le)).uniform
  refine ⟨k,fun η he => ?_⟩
  obtain ⟨C,hC,hb⟩ := hk η he
  exact ⟨C,hC,fun n x ok => lift_execution P x ok (hb n x.length)⟩

end CVP.Parameters
