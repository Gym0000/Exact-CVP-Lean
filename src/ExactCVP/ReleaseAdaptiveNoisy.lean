import ExactCVP.ReleaseAdaptiveExample

/-!
# A closed noisy guest for one legal yes query

The two coins erase the tag on exactly one of the four outcomes. The
header remains one, so this is a malformed buffer. In all other cases
the guest stores the valid true bit. No global solver property is claimed.
-/

namespace CVPRelease.Adaptive.Noisy

open LinftySVP.Algorithm CVPRelease.Flow
open scoped ENNReal

def guest : Program :=
  [.randBit 0, .randBit 1, .mul 2 0 1, .const 0 1, .sub 1 0 2, .add 1 1 1]

noncomputable section

def coins := coin.bind fun a => coin.map (Prod.mk a)

theorem coins_mass (a b : Bool) : coins (a,b) = (2 : ℝ≥0∞)⁻¹ * 2⁻¹ := by
  cases a <;> cases b <;>
    simp [coins, PMF.bind_apply, PMF.map_apply, tsum_fintype] <;> rfl

theorem coins_support (a b : Bool) : (a,b) ∈ coins.support := by
  rw [PMF.mem_support_iff, coins_mass]
  exact mul_ne_zero (by simp) (by simp)

variable (x : List Bool)

def initial := init (loadBits x)
def first (a : Bool) := Fresh.writeState (initial x) 0 (Fresh.bitValue a) 0
def second (a b : Bool) := Fresh.writeState (first x a) 1 (Fresh.bitValue b) 0
def product (a b : Bool) := deterministicState (second x a b) (.mul 2 0 1)
def header (a b : Bool) := constState (product x a b) 0 1
def diff (a b : Bool) := deterministicState (header x a b) (.sub 1 0 2)
def tag (a b : Bool) := deterministicState (diff x a b) (.add 1 1 1)
def result (c : Bool × Bool) : State := { tag x c.1 c.2 with halted := true }

theorem suffix (a b : Bool) :
    run guest 5 (second x a b) = PMF.pure (result x (a,b)) := by
  have mul : run guest 1 (second x a b) = PMF.pure (product x a b) := by
    rw [run_one]
    exact step_deterministic _ _ (.mul 2 0 1) rfl rfl (by decide) (by intro i h; cases h)
  have set : run guest 1 (product x a b) = PMF.pure (header x a b) := by
    rw [run_one]
    exact step_const _ _ 0 1 rfl rfl
  have sub : run guest 1 (header x a b) = PMF.pure (diff x a b) := by
    rw [run_one]
    exact step_deterministic _ _ (.sub 1 0 2) rfl rfl (by decide) (by intro i h; cases h)
  have add : run guest 1 (diff x a b) = PMF.pure (tag x a b) := by
    rw [run_one]
    exact step_deterministic _ _ (.add 1 1 1) rfl rfl (by decide) (by intro i h; cases h)
  rw [show 5 = 1 + (1 + (1 + (1 + 1))) from rfl, run_add, mul, PMF.pure_bind,
    run_add, set, PMF.pure_bind, run_add, sub, PMF.pure_bind, run_add, add, PMF.pure_bind,
    run_one]
  have live : (tag x a b).halted = false := rfl
  have past : guest[(tag x a b).pc]? = none := rfl
  simp only [step, FasterSVP.RAM.step, live, Bool.false_eq_true, ↓reduceIte, past, result]

theorem seven : run guest 7 (initial x) = coins.map (result x) := by
  have toss : run guest 1 (initial x) = coin.map (first x) := Fresh.coin_run (d := 0) rfl rfl
  rw [show 7 = 1 + (1 + 5) from rfl, run_add, toss, PMF.bind_map, coins, PMF.map_bind]
  apply Flow.bind_on
  intro a _
  have toss' : run guest 1 (first x a) = coin.map (second x a) :=
    Fresh.coin_run (d := 1) rfl rfl
  simp only [Function.comp_apply, run_add, toss', PMF.bind_map, PMF.map_comp]
  exact Flow.bind_on (fun b _ => suffix x a b)

def charge (a b : Bool) := (result x (a,b)).time + (result x (a,b)).peak
def budget := 7 + charge x false false + charge x false true + charge x true false +
  charge x true true

theorem law : execute guest x (budget x + 1) = coins.map (result x) := by
  change run guest (budget x + 1) (initial x) = _
  rw [run_fuel_independent guest (initial x) (fuel := 7) (by unfold budget; omega) ?_, seven]
  intro t ht
  rw [seven] at ht
  obtain ⟨c, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
  rfl

theorem cells (a b : Bool) :
    (result x (a,b)).mem 0 = 1 ∧
    (result x (a,b)).mem 1 = if a && b then 0 else 2 := by
  cases a <;> cases b <;>
    simp [result, tag, diff, header, product, second, first, Fresh.writeState, Fresh.bitValue,
      deterministicState, constState, FasterSVP.RAM.Instr.exec,
      FasterSVP.RAM.State.advance, Finsupp.update_apply]

theorem stored {m : Memory} (len : m 0 = 1) (bit : m 1 = 2) : Spec.Stores m [true] := by
  unfold Spec.Stores WellFormedBuffer readBits
  rw [len]
  constructor
  · refine ⟨by decide, ?_⟩
    intro i
    obtain rfl : i = ⟨0, by decide⟩ := Fin.eq_zero i
    exact Or.inr bit
  · simp [List.ofFn_succ, bit]

theorem malformed :
    (result x (true,true)) ∈ (execute guest x (budget x + 1)).support ∧
    ¬ WellFormedBuffer (result x (true,true)).mem := by
  rw [law]
  refine ⟨(PMF.mem_support_map_iff ..).mpr ⟨_, coins_support true true, rfl⟩, ?_⟩
  intro h
  obtain ⟨head, zero⟩ := cells x true true
  have test := h.2 ⟨0, by rw [head]; decide⟩
  change (result x (true,true)).mem 1 = 1 ∨ (result x (true,true)).mem 1 = 2 at test
  rw [zero] at test
  contradiction

theorem trial : Spec.Trial guest x (budget x) (fun _ => True)
    (fun m => Spec.Stores m [true]) := by
  constructor
  · intro t ht
    rw [law] at ht
    obtain ⟨⟨a,b⟩, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
    refine ⟨rfl, ?_, ?_, trivial⟩ <;> unfold budget charge <;> cases a <;> cases b <;> omega
  · rw [law, PMF.toOuterMeasure_map_apply]
    have mass : (2 : ℝ≥0∞) / 3 ≤ coins.toOuterMeasure {c | c ≠ (true,true)} := by
      have fin : coins.toOuterMeasure {c | c ≠ (true,true)} ≠ ⊤ := by
        rw [PMF.toOuterMeasure_apply]
        exact coins.tsum_coe_indicator_ne_top _
      rw [← ENNReal.toReal_le_toReal (by finiteness) fin, Walk.miss_mass, coins_mass]
      norm_num [ENNReal.toReal_div, ENNReal.toReal_mul]
    apply mass.trans
    apply coins.toOuterMeasure.mono
    rintro ⟨a,b⟩ h
    refine stored (cells x a b).1 ?_
    rw [(cells x a b).2]
    change (a,b) ≠ (true,true) at h
    cases a <;> cases b <;> first | rfl | contradiction

end

#print axioms guest
#print axioms seven
#print axioms law
#print axioms malformed
#print axioms trial

end CVPRelease.Adaptive.Noisy
