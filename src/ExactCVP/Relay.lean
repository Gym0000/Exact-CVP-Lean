import CVPMachine.Algorithm.Specification
import LinftySVP.Algorithm.Specification

/-!
# Transport from the FasterSVP RAM to the isolated CVPMachine RAM

State projection, instruction translation, PMF induction, and support transport
between the two log-cost RAM definitions. Here we prove the step law directly on
the translated program, with no dependency on any particular client program.

After `open Pilot.Relay`, use `lower P` for program text, `toFasterState` for
the projection used in `run_back`, and `toLatticeState` for the inverse used
in `lift_pure`. Neither direction resets the program counter or the clocks.
-/

namespace Pilot.Relay

/-- Translate one instruction, retaining absolute jump targets and register numbers. -/
def lowerInstr : FasterSVP.RAM.Instr → CVPMachine.RAM.Instr
  | .const d z => .const d z
  | .add d a b => .add d a b
  | .sub d a b => .sub d a b
  | .mul d a b => .mul d a b
  | .ediv d a b => .ediv d a b
  | .emod d a b => .emod d a b
  | .load d a => .load d a
  | .store a s => .store a s
  | .jmpPos a t => .jmpPos a t
  | .randBit d => .randBit d
  | .halt => .halt

def lower (P : FasterSVP.RAM.Program) : CVPMachine.RAM.Program :=
  P.map lowerInstr

@[simp] theorem lower_length (P : FasterSVP.RAM.Program) : (lower P).length = P.length :=
  List.length_map lowerInstr

theorem lower_append (P Q : FasterSVP.RAM.Program) :
    lower (P ++ Q) = lower P ++ lower Q :=
  List.map_append

theorem lower_fetch (P : FasterSVP.RAM.Program) (pc : ℕ) :
    (lower P)[pc]? = P[pc]?.map lowerInstr :=
  List.getElem?_map

theorem lower_cost (m : ℕ →₀ ℤ) (i : FasterSVP.RAM.Instr) :
    (lowerInstr i).cost m = i.cost m := by cases i <;> rfl

theorem lower_exec (pc : ℕ) (m : ℕ →₀ ℤ) (i : FasterSVP.RAM.Instr) :
    (lowerInstr i).exec pc m = i.exec pc m := by cases i <;> rfl

@[simp] theorem lowerInstr_randBit_iff (i : FasterSVP.RAM.Instr) (d : ℕ) :
    lowerInstr i = .randBit d ↔ i = .randBit d := by
  cases i <;> simp [lowerInstr]

/-- The exact set of destinations of random instructions is preserved. -/
@[simp] theorem lower_randBit_mem (P : FasterSVP.RAM.Program) (d : ℕ) :
    CVPMachine.RAM.Instr.randBit d ∈ lower P ↔ FasterSVP.RAM.Instr.randBit d ∈ P := by
  simp [lower]

theorem lower_noRandom (P : FasterSVP.RAM.Program) :
    (∀ d, CVPMachine.RAM.Instr.randBit d ∉ lower P) ↔
      ∀ d, FasterSVP.RAM.Instr.randBit d ∉ P := by
  simp only [lower_randBit_mem]

/-- The same syntactic check as the source client's `NoRandom`, defined locally. -/
def oldClean : FasterSVP.RAM.Instr → Bool
  | .const _ _ | .add _ _ _ | .sub _ _ _ | .mul _ _ _ | .ediv _ _ _ | .emod _ _ _
  | .load _ _ | .store _ _ | .jmpPos _ _ | .halt => true
  | .randBit _ => false

def clean : CVPMachine.RAM.Instr → Bool
  | .const _ _ | .add _ _ _ | .sub _ _ _ | .mul _ _ _ | .ediv _ _ _ | .emod _ _ _
  | .load _ _ | .store _ _ | .jmpPos _ _ | .halt => true
  | .randBit _ => false

/-- Even unreachable random instructions are reflected by this test. -/
theorem lower_all_clean (P : FasterSVP.RAM.Program) :
    (lower P).all clean = P.all oldClean := by
  have test : clean ∘ lowerInstr = oldClean := by
    funext i
    cases i <;> rfl
  rw [lower, List.all_map, test]

/-- Accept the wildcard test used by `RSA.Spec.NoRandom` without importing RSA. -/
theorem clean_transfer {P : FasterSVP.RAM.Program}
    (h : P.all (fun i => match i with | .randBit _ => false | _ => true) = true) :
    (lower P).all clean = true := by
  have same : oldClean = (fun i => match i with | .randBit _ => false | _ => true) := by
    funext i
    cases i <;> rfl
  rw [lower_all_clean, same]
  exact h

/-- Copy all five fields without inspecting the memory. Parameterizing the
memory lets this operation be audited independently of the two machines.
Both concrete `State` types below inherit the dependencies of `Finsupp`. -/
def copyState {S T M : Type} (mk : ℕ → M → Bool → ℕ → ℕ → T)
    (pc : S → ℕ) (mem : S → M) (halted : S → Bool) (time peak : S → ℕ) (s : S) : T :=
  mk (pc s) (mem s) (halted s) (time s) (peak s)

-- These scoped specializations keep the concrete Finsupp types in the
-- semantic statements. Clients can use both names with `open Pilot.Relay`.
scoped notation "toFasterState" =>
  (copyState FasterSVP.RAM.State.mk CVPMachine.RAM.State.pc
    CVPMachine.RAM.State.mem CVPMachine.RAM.State.halted
    CVPMachine.RAM.State.time CVPMachine.RAM.State.peak)

scoped notation "toLatticeState" =>
  (copyState CVPMachine.RAM.State.mk FasterSVP.RAM.State.pc
    FasterSVP.RAM.State.mem FasterSVP.RAM.State.halted
    FasterSVP.RAM.State.time FasterSVP.RAM.State.peak)

@[simp] theorem toFasterState_toLatticeState (s : FasterSVP.RAM.State) :
    toFasterState (toLatticeState s) = s := rfl

@[simp] theorem toLatticeState_toFasterState (s : CVPMachine.RAM.State) :
    toLatticeState (toFasterState s) = s := rfl

@[simp] theorem toFasterState_pc (s : CVPMachine.RAM.State) :
    (toFasterState s).pc = s.pc := rfl
@[simp] theorem toFasterState_mem (s : CVPMachine.RAM.State) :
    (toFasterState s).mem = s.mem := rfl
@[simp] theorem toFasterState_halted (s : CVPMachine.RAM.State) :
    (toFasterState s).halted = s.halted := rfl
@[simp] theorem toFasterState_time (s : CVPMachine.RAM.State) :
    (toFasterState s).time = s.time := rfl
@[simp] theorem toFasterState_peak (s : CVPMachine.RAM.State) :
    (toFasterState s).peak = s.peak := rfl

@[simp] theorem toLatticeState_pc (s : FasterSVP.RAM.State) :
    (toLatticeState s).pc = s.pc := rfl
@[simp] theorem toLatticeState_mem (s : FasterSVP.RAM.State) :
    (toLatticeState s).mem = s.mem := rfl
@[simp] theorem toLatticeState_halted (s : FasterSVP.RAM.State) :
    (toLatticeState s).halted = s.halted := rfl
@[simp] theorem toLatticeState_time (s : FasterSVP.RAM.State) :
    (toLatticeState s).time = s.time := rfl
@[simp] theorem toLatticeState_peak (s : FasterSVP.RAM.State) :
    (toLatticeState s).peak = s.peak := rfl

theorem space_eq (m : ℕ →₀ ℤ) : CVPMachine.RAM.space m = FasterSVP.RAM.space m := rfl

theorem loadBits_eq (x : List Bool) :
    CVPMachine.Algorithm.loadBits x = LinftySVP.Algorithm.loadBits x := rfl

@[simp] theorem toFasterState_init (m : ℕ →₀ ℤ) :
    toFasterState (CVPMachine.RAM.init m) = FasterSVP.RAM.init m := rfl

@[simp] theorem toLatticeState_init (m : ℕ →₀ ℤ) :
    toLatticeState (FasterSVP.RAM.init m) = CVPMachine.RAM.init m := rfl

/-- The random case composes the fair coin's map with the state projection. -/
theorem step_back (P : FasterSVP.RAM.Program) (s : CVPMachine.RAM.State) :
    (CVPMachine.RAM.step (lower P) s).map toFasterState =
      FasterSVP.RAM.step P (toFasterState s) := by
  rcases s with ⟨pc, m, _ | _, time, peak⟩
  · simp only [CVPMachine.RAM.step, FasterSVP.RAM.step, copyState, lower_fetch,
      Bool.false_eq_true, ite_false]
    cases P[pc]? with
    | none => exact PMF.pure_map _ _
    | some i =>
      cases i <;> simp only [Option.map_some, lowerInstr, PMF.pure_map, PMF.map_comp] <;> rfl
  · exact PMF.pure_map _ _

/-- Equality of the entire law at every fuel, without a well-formedness premise. -/
theorem run_back (P : FasterSVP.RAM.Program) (fuel : ℕ) (s : CVPMachine.RAM.State) :
    (CVPMachine.RAM.run (lower P) fuel s).map toFasterState =
      FasterSVP.RAM.run P fuel (toFasterState s) := by
  induction fuel generalizing s with
  | zero => exact PMF.pure_map _ _
  | succ k ih =>
    rw [CVPMachine.RAM.run, FasterSVP.RAM.run, PMF.map_bind, ← step_back, PMF.bind_map]
    simp only [ih, Function.comp_def]

theorem execute_back (P : FasterSVP.RAM.Program) (x : List Bool) (fuel : ℕ) :
    (CVPMachine.Algorithm.execute (lower P) x fuel).map toFasterState =
      LinftySVP.Algorithm.execute P x fuel :=
  run_back P fuel (CVPMachine.RAM.init (CVPMachine.Algorithm.loadBits x))

/-- Transport a law in the opposite direction by the inverse state map. -/
theorem run_forward (P : FasterSVP.RAM.Program) (fuel : ℕ) (s : FasterSVP.RAM.State) :
    (FasterSVP.RAM.run P fuel s).map toLatticeState =
      CVPMachine.RAM.run (lower P) fuel (toLatticeState s) := by
  have h := congrArg (PMF.map toLatticeState) (run_back P fuel (toLatticeState s))
  rw [PMF.map_comp, show toLatticeState ∘ toFasterState = id from rfl, PMF.map_id,
    toFasterState_toLatticeState] at h
  exact h.symm

theorem execute_forward (P : FasterSVP.RAM.Program) (x : List Bool) (fuel : ℕ) :
    (LinftySVP.Algorithm.execute P x fuel).map toLatticeState =
      CVPMachine.Algorithm.execute (lower P) x fuel :=
  run_forward P fuel (FasterSVP.RAM.init (LinftySVP.Algorithm.loadBits x))

/-- The probability of each individual final state is unchanged. -/
theorem run_mass (P : FasterSVP.RAM.Program) (fuel : ℕ) (s t : CVPMachine.RAM.State) :
    CVPMachine.RAM.run (lower P) fuel s t =
      FasterSVP.RAM.run P fuel (toFasterState s) (toFasterState t) := by
  rw [← run_back, PMF.map_apply, tsum_eq_single t]
  · simp
  · intro u hu
    apply ite_eq_right
    intro eq
    have same : u = t := congrArg toLatticeState eq.symm
    exact hu same

theorem execute_mass (P : FasterSVP.RAM.Program) (x : List Bool) (fuel : ℕ)
    (t : CVPMachine.RAM.State) :
    CVPMachine.Algorithm.execute (lower P) x fuel t =
      LinftySVP.Algorithm.execute P x fuel (toFasterState t) :=
  run_mass P fuel (CVPMachine.RAM.init (CVPMachine.Algorithm.loadBits x)) t

/-- Joint law of charged time, peak space and PC, including their correlations. -/
theorem run_counters (P : FasterSVP.RAM.Program) (fuel : ℕ) (s : CVPMachine.RAM.State) :
    (CVPMachine.RAM.run (lower P) fuel s).map (fun t => (t.time, t.peak, t.pc)) =
      (FasterSVP.RAM.run P fuel (toFasterState s)).map (fun t => (t.time, t.peak, t.pc)) := by
  rw [← run_back, PMF.map_comp]
  rfl

theorem execute_counters (P : FasterSVP.RAM.Program) (x : List Bool) (fuel : ℕ) :
    (CVPMachine.Algorithm.execute (lower P) x fuel).map (fun t => (t.time, t.peak, t.pc)) =
      (LinftySVP.Algorithm.execute P x fuel).map (fun t => (t.time, t.peak, t.pc)) :=
  run_counters P fuel (CVPMachine.RAM.init (CVPMachine.Algorithm.loadBits x))

/-- A deterministic segment may return to any PC, with either value of `halted`. -/
theorem lift_pure {P : FasterSVP.RAM.Program} {fuel : ℕ} {s t : FasterSVP.RAM.State}
    (h : FasterSVP.RAM.run P fuel s = PMF.pure t) :
    CVPMachine.RAM.run (lower P) fuel (toLatticeState s) = PMF.pure (toLatticeState t) := by
  rw [← run_forward, h, PMF.pure_map]

theorem lift_execute_pure {P : FasterSVP.RAM.Program} {x : List Bool} {fuel : ℕ}
    {t : FasterSVP.RAM.State} (h : LinftySVP.Algorithm.execute P x fuel = PMF.pure t) :
    CVPMachine.Algorithm.execute (lower P) x fuel = PMF.pure (toLatticeState t) := by
  rw [← execute_forward, h, PMF.pure_map]

/-- A running segment returns to a caller-specified PC. The predicate can
refer to the initial state, the exact result memory and both counters. -/
theorem lift_return {P : FasterSVP.RAM.Program} {fuel ret : ℕ} {s : FasterSVP.RAM.State}
    {post : FasterSVP.RAM.State → Prop}
    (h : ∃ t, FasterSVP.RAM.run P fuel s = PMF.pure t ∧
      t.pc = ret ∧ t.halted = false ∧ post t) :
    ∃ t, CVPMachine.RAM.run (lower P) fuel (toLatticeState s) = PMF.pure t ∧
      t.pc = ret ∧ t.halted = false ∧ post (toFasterState t) := by
  obtain ⟨t, ht, pc, live, out⟩ := h
  exact ⟨toLatticeState t, lift_pure ht, pc, live, out⟩

theorem run_support_iff (P : FasterSVP.RAM.Program) (fuel : ℕ)
    (s t : CVPMachine.RAM.State) :
    t ∈ (CVPMachine.RAM.run (lower P) fuel s).support ↔
      toFasterState t ∈ (FasterSVP.RAM.run P fuel (toFasterState s)).support := by
  rw [PMF.mem_support_iff, PMF.mem_support_iff, run_mass]

theorem execute_support_iff (P : FasterSVP.RAM.Program) (x : List Bool) (fuel : ℕ)
    (t : CVPMachine.RAM.State) :
    t ∈ (CVPMachine.Algorithm.execute (lower P) x fuel).support ↔
      toFasterState t ∈ (LinftySVP.Algorithm.execute P x fuel).support :=
  run_support_iff P fuel (CVPMachine.RAM.init (CVPMachine.Algorithm.loadBits x)) t

theorem lift_run_post {P : FasterSVP.RAM.Program} {fuel : ℕ} {s : FasterSVP.RAM.State}
    {post : FasterSVP.RAM.State → Prop}
    (h : ∀ t ∈ (FasterSVP.RAM.run P fuel s).support, post t) :
    ∀ t ∈ (CVPMachine.RAM.run (lower P) fuel (toLatticeState s)).support, post (toFasterState t) :=
  fun t ht => h _ ((run_support_iff P fuel (toLatticeState s) t).mp ht)

/-- An arbitrary final-state predicate transfers even for randomized programs. -/
theorem lift_post {P : FasterSVP.RAM.Program} {x : List Bool} {fuel : ℕ}
    {post : FasterSVP.RAM.State → Prop}
    (h : ∀ t ∈ (LinftySVP.Algorithm.execute P x fuel).support, post t) :
    ∀ t ∈ (CVPMachine.Algorithm.execute (lower P) x fuel).support, post (toFasterState t) :=
  fun t ht => h _ ((execute_support_iff P x fuel t).mp ht)

theorem lift_everyExecution {P : FasterSVP.RAM.Program} {x : List Bool} {fuel T S : ℕ}
    {ok : (ℕ →₀ ℤ) → Prop} (h : LinftySVP.Algorithm.EveryExecution P x fuel T S ok) :
    CVPMachine.Algorithm.EveryExecution (lower P) x fuel T S ok :=
  lift_post (post := fun t => t.halted = true ∧ t.time ≤ T ∧ t.peak ≤ S ∧ ok t.mem) h

end Pilot.Relay
