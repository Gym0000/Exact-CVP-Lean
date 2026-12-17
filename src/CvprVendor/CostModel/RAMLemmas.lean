module

public import CvprVendor.CostModel.RAM

@[expose] public section


/-!
# Layer-B RAM semantics and toy programs

## Modelling notes
These are auxiliary statements about the embedded RAM, not numbered paper lemmas.
Memory and costs are exactly those of `RAM.lean`. In particular the coin program
costs two units (the specification's suggested three is corrected by evaluation).
-/

noncomputable section
namespace CvprFasterSVP.RAM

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

end CvprFasterSVP.RAM
