module

public import CvprLinfty.Layered.WordRAMSpec

/-! # Charged word RAM

Top-level specifications are stated on this machine. It reuses the transitions of the word RAM
(`CvprFasterSVP.GDD26.WordRAM.stepO`: instruction set, memory, coin, oracle calls charged `1 + |query| + |reply|`) and
updates the resource fields so that time counts word instructions including the final halt and space counts
peak dense bits up to the highest address accessed.

* **Space by accessed addresses.** Every step charges `w · accessEnd`, one past the highest address the
  instruction reads or writes (effective address of indirect accesses; register, query and reply ranges of an
  oracle call); the initial state charges the input header and all input bits; a halt charges the output header
  and the whole output buffer.
* **Implicit halt is charged.** Fetching beyond the program text halts and costs one time unit, like `.halt`.
* **Causal oracles.** An `oracle a` instruction is answered by `O tr q`, where `tr` is the transcript of earlier
  queries and replies and `q` the query string; the pair is appended to the transcript. Oracle-free programs run
  with the trivial oracle, which they never call. -/

@[expose] public section

noncomputable section

namespace GDD.Spec

open CvprFasterSVP.GDD26.WordRAM

/-- The query–reply history of an execution. -/
abbrev Transcript := List (List Bool × List Bool)

/-- A causal oracle answers a query using the whole earlier history. -/
abbrev CausalOracle := Transcript → List Bool → List Bool

/-- A word-RAM state together with the transcript so far. -/
structure StateC where
  st : CvprFasterSVP.GDD26.WordRAM.State
  tr : Transcript

/-- The uncharged transition: `stepO`, with an `oracle` instruction answered by the causal oracle and recorded. -/
def stepC (w : ℕ) (O : CausalOracle) (P : Program) (c : StateC) : PMF StateC :=
  if c.st.halted then PMF.pure c else
  match P[c.st.pc]? with
  | some (CvprFasterSVP.GDD26.WordRAM.Instr.oracle a) =>
      let q := readBitsAt c.st.mem (c.st.mem a)
      let ans := O c.tr q
      (stepO w (fun _ => ans) P c.st).map fun s => ⟨s, c.tr ++ [(q, ans)]⟩
  | _ => (stepO w noOracle P c.st).map fun s => ⟨s, c.tr⟩

/-- One past the largest address accessed by an instruction in state `c`. A halt lets the observer read the output
header and the whole output buffer. -/
def accessEnd (O : CausalOracle) (c : StateC) : Instr → ℕ
  | .const d _ | .randBit d | .jnz d _ => d + 1
  | .add d a b | .addCarry d a b | .sub d a b | .mul d a b | .mulHigh d a b
  | .div d a b | .mod d a b | .lt d a b => max d (max a b) + 1
  | .load d a sc o | .store a sc o d => max (max d a) (sc * c.st.mem a + o) + 1
  | .oracle a =>
    let p := c.st.mem a
    let ans := O c.tr (readBitsAt c.st.mem p)
    max a (p + max (c.st.mem p) ans.length) + 1
  | .halt => c.st.mem 0 + 1

/-- The initial state on input `bits`, charging the input header and all input cells. -/
def chargedInit (w : ℕ) (bits : List Bool) : StateC :=
  let s := init w (loadInput bits)
  ⟨{ s with peak := max s.peak (w * (1 + bits.length)) }, []⟩

/-- One charged step: the same transition, with accessed addresses charged to the peak and the implicit halt
charged one time unit. Halted states are absorbing. -/
def chargedStep (w : ℕ) (O : CausalOracle) (P : Program) (c : StateC) : PMF StateC :=
  if c.st.halted then PMF.pure c else
    let i := P[c.st.pc]?
    (stepC w O P c).map fun t =>
      ⟨{ t.st with peak := max t.st.peak (w * accessEnd O c (i.getD .halt)),
                   time := t.st.time + (if i.isNone then 1 else 0) }, t.tr⟩

/-- Run for at most `fuel` charged steps. -/
def chargedRun (w : ℕ) (O : CausalOracle) (P : Program) : ℕ → StateC → PMF StateC
  | 0, c => PMF.pure c
  | k + 1, c => (chargedStep w O P c).bind (chargedRun w O P k)

/-- The execution law of an oracle program on input `bits`. -/
def chargedExecC (w : ℕ) (O : CausalOracle) (P : Program) (bits : List Bool) (fuel : ℕ) : PMF StateC :=
  chargedRun w O P fuel (chargedInit w bits)

/-- The trivial oracle; oracle-free programs never call it. -/
def silentOracle : CausalOracle := fun _ _ => []

/-- The execution law of an oracle-free program on input `bits`. -/
def chargedExec (w : ℕ) (P : Program) (bits : List Bool) (fuel : ℕ) : PMF State :=
  (chargedExecC w silentOracle P bits fuel).map StateC.st

/-- Every execution halts within `T` word instructions and peak `S` bits, with an output satisfying `Ok`.
Fuel only bounds the observation; reaching it without halting is a violation. -/
def EveryChargedExecution (w : ℕ) (Q : Program) (x : List Bool) (fuel T S : ℕ)
    (Ok : List Bool → Prop) : Prop :=
  ∀ t ∈ (chargedExec w Q x fuel).support,
    t.halted = true ∧ t.time ≤ T ∧ t.peak ≤ S ∧ Ok (readOutput t.mem)

/-- The probability that the run halted with an output in `Good`. -/
def chargedOutputProb (w : ℕ) (Q : Program) (x : List Bool) (fuel : ℕ) (Good : List Bool → Prop) : ENNReal :=
  (chargedExec w Q x fuel).toOuterMeasure {t | t.halted = true ∧ Good (readOutput t.mem)}

end GDD.Spec
