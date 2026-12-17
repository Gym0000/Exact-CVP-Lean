module

public import LinftySVP.Layered.Heap
public import LinftySVP.Layered.Price
public import LinftySVP.Algorithm.Constructors.ResourceRulesReturning

@[expose] public section


/-! Placed fragments use the caller's existing continuation and resource envelope. -/

noncomputable section
namespace LinftySVP.Layered
open Algorithm Structured Constructors Resources ResourceRulesReturning LinkedBounds

theorem test_run {prog : Program} {s : State} {r target : ℕ} (live : s.halted = false)
    (hp : prog[s.pc]? = some (.jmpPos r target)) :
    run prog 1 s = PMF.pure (testState r target s) := by
  rw [run_one]
  exact step_deterministic prog s _ live hp (by intro h; cases h) (by intro a h; cases h)

end LinftySVP.Layered
