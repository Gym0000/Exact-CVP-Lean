import ExactCVP.ReleaseRepeatBoundary

/-!
# A placed two-call example with a genuinely random guest

The guest randomizes its output length. On the short path the original
true tag remains. On the long path the guest also writes a negative tag.
The host starts with dirty scratch and the smallest legal source address.
-/
namespace CVPRelease.Repeat.Example

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered (test_run)
open Guest CVPRelease.Flow
open scoped ENNReal

def guest : Program := [.randBit 0, .jmpPos 0 3, .const 1 (-7)]

noncomputable section

def initial := init (loadBits [true])
def toss (b : Bool) := Fresh.writeState initial 0 (Fresh.bitValue b) 0
def branch (b : Bool) := testState 0 3 (toss b)
def last (b : Bool) := if b then branch b else constState (branch b) 1 (-7)
def result (b : Bool) : State := { last b with halted := true }

theorem branch_pc (b : Bool) : (branch b).pc = if b then 3 else 2 := by
  simp [branch, testState_pc, toss, Fresh.writeState, FasterSVP.RAM.State.advance,
    Fresh.bitValue, initial, init, FasterSVP.RAM.init]
  cases b <;> decide

theorem fall {u : State} (live : u.halted = false) (pc : u.pc = 3) :
    run guest 1 u = PMF.pure { u with halted := true } := by
  rw [run_one]
  simp [step, FasterSVP.RAM.step, live, pc, guest]

theorem suffix (b : Bool) : run guest 3 (toss b) = PMF.pure (result b) := by
  have test : run guest 1 (toss b) = PMF.pure (branch b) :=
    test_run (r := 0) (target := 3) rfl rfl
  rw [show 3 = 1+2 by decide, run_add, test, PMF.pure_bind, show 2 = 1+1 by decide, run_add]
  cases b with
  | false =>
    have fetch : guest[(branch false).pc]? = some (.const 1 (-7)) := by rw [branch_pc]; rfl
    rw [run_one, step_const guest _ 1 (-7) rfl fetch, PMF.pure_bind]
    exact fall rfl (by change (branch false).pc + 1 = 3; rw [branch_pc]; rfl)
  | true =>
    rw [fall rfl (branch_pc true), PMF.pure_bind, run_halted _ _ _ rfl]
    rfl

theorem four : run guest 4 initial = coin.map result := by
  have first : run guest 1 initial = coin.map toss := Fresh.coin_run (d := 0) rfl rfl
  rw [show 4 = 1+3 by decide, run_add, first, PMF.bind_map]
  exact Flow.bind_on (fun b _ => suffix b)

def budget := 4 + (result false).time + (result false).peak + (result true).time + (result true).peak

theorem law : execute guest [true] (budget+1) = coin.map result := by
  change run guest (budget+1) initial = _
  rw [run_fuel_independent guest initial (fuel := 4) (by unfold budget; omega) ?_, four]
  intro t ht
  rw [four] at ht
  obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
  rfl

theorem trial : Spec.Trial guest [true] budget (fun _ => True) (fun _ => True) := by
  constructor
  · intro t ht
    rw [law] at ht
    obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
    refine ⟨rfl, ?_, ?_, trivial⟩ <;> unfold budget <;> cases b <;> omega
  · rw [(PMF.toOuterMeasure_apply_eq_one_iff ..).mpr (fun _ _ => trivial)]
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div]

theorem bit (b : Bool) : Vote.observe (result b).mem = b := by
  have tag : loadBits [true] 1 = 2 := loadBits_bit [true] ⟨0, by decide⟩
  cases b <;> simp [Vote.observe, Vote.observeCells, result, last, branch, testState,
    deterministicState, FasterSVP.RAM.Instr.exec, constState, FasterSVP.RAM.State.advance,
    toss, Fresh.writeState, Fresh.bitValue, Finsupp.update_apply, initial, init, FasterSVP.RAM.init,
    tag]

theorem fair : Vote.trialBit guest [true] budget = coin := by
  rw [Vote.trialBit, law, PMF.map_comp]
  have eq : (fun s : State => Vote.observe s.mem) ∘ result = id := funext bit
  rw [eq, PMF.map_id]

def memory : Memory :=
  let args := (((0 : Memory).update 218 2).update 219 257).update 220 259
  let source := (args.update 257 1).update 258 2
  ((source.update 216 (-20)).update 217 123456).update 221 (-23)

def caller : State := { init memory with pc := 2 }

theorem start : Start 259 257 2 caller [true] := by
  refine ⟨rfl, init_wellFormed memory, ?_, ?_, ?_, by decide, by decide, ?_, ?_, ?_⟩
  · simp [caller, init, FasterSVP.RAM.init, memory, Finsupp.update_apply]
  · simp [caller, init, FasterSVP.RAM.init, memory, Finsupp.update_apply]
  · simp [caller, init, FasterSVP.RAM.init, memory, Finsupp.update_apply]
  · simp [caller, init, FasterSVP.RAM.init, memory, Finsupp.update_apply]
  · intro i
    have ei : i = ⟨0, by decide⟩ := Fin.eq_zero i
    simp [ei, caller, init, FasterSVP.RAM.init, memory, Finsupp.update_apply, Pilot.B.tag]
  · intro a ha
    change memory a = 0
    simp only [memory, Finsupp.update_apply]
    split_ifs <;> first | omega | rfl

end

def host : Program := [.halt, .halt] ++ code 2 guest ++ [.const 229 (-1), .halt]

/-- The continuation would overwrite the answer immediately. At the
actual return the true probability is one quarter, the two orders of a
tie together have probability one half, and both visits
entered at PC 8. -/
theorem two_coin :
    ∃ μ, Run host guest 259 257 2 caller [true] budget μ ∧
      μ.toOuterMeasure {y | y.state.mem 229 = 1} = (1 : ℝ≥0∞)/4 ∧
      μ.toOuterMeasure {y | y.state.mem 216 = 1 ∧ y.state.mem 229 = 0} = (1 : ℝ≥0∞)/2 ∧
      ∀ y ∈ μ.support, host[y.state.pc]? = some (.const 229 (-1)) ∧
        ∃ a b : Visit, a.input.pc = 8 ∧ b.input.pc = 8 ∧
          History host guest 259 257 2 caller [true] budget ⟨[a,b],y.state,y.ticks⟩ := by
  have pl : Placed host caller.pc (code caller.pc guest) :=
    placed_code [.halt, .halt] guest [.const 229 (-1), .halt]
  obtain ⟨μ, h⟩ := repeat_call pl start trial
  refine ⟨μ, h, ?_, ?_, ?_⟩
  · rw [h.two, fair]
    change ((2 : ℝ≥0∞)⁻¹)^2 = _
    rw [← ENNReal.inv_pow, one_div]
    norm_num
  · rw [h.two_tie, fair]
    change (2 : ℝ≥0∞)⁻¹ * 2⁻¹ + 2⁻¹ * 2⁻¹ = 1/2
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div, ENNReal.toReal_mul]
  · intro y hy
    obtain ⟨vs, hist, len, _⟩ := h.history hy
    obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp len
    refine ⟨?_, a, b, (hist.each a (by simp)).1.site, (hist.each b (by simp)).1.site, hist⟩
    rw [(h.valid y hy).next]
    rfl

#print axioms guest
#print axioms host
#print axioms trial
#print axioms two_coin

end CVPRelease.Repeat.Example
