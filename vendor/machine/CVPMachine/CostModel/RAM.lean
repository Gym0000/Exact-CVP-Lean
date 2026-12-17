-- Adapted for the Lean 4.36 module system. See NOTICE.md.
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Finsupp.Single
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Ground-truth cost model: a randomized log-cost RAM

This file fixes the *machine model* in which the log-cost running-time theorems are stated
(see `LinftySVP/Algorithm/Specification.lean`).

## Why a deep embedding
If an algorithm is a shallow Lean function or monadic value, every SVP statement
"there is an algorithm with cost ≤ T" is trivially true: a Lean function can compute a shortest
vector noncomputably at zero charged cost. To make existential running-time statements
meaningful, the algorithm must be a *program text* that can manipulate data only through
charged instructions. We therefore use a small deep-embedded random-access machine.

## The machine
* Memory: finitely many nonzero cells, `ℕ →₀ ℤ` (unbounded integers, all other cells 0).
* Instructions (`Instr`): constants, `+ − × ÷ mod` on cells, indirect load/store (arrays),
  conditional jump on `> 0`, a fair random bit, and halt. A program counter that leaves the
  code acts as halt.
* **Logarithmic cost** (bit-cost) charging (`Instr.cost`): every instruction costs
  `1 +` the bit lengths of all operands and addresses it touches. Multiplication, division
  and mod cost `(ℓ(x)+1)(ℓ(y)+1)` (schoolbook bit complexity), so big numbers cannot be
  manipulated cheaply.
* **Space** (`space`) of a memory is `∑` over nonzero cells of `ℓ(address) + ℓ(value) + 1`.
  The machine records the **peak** space over the run.
* Randomness: `randBit` writes a uniform bit. The semantics of `n` steps is a `PMF State`.

The log-cost RAM is polynomially equivalent to multitape Turing machines (bit complexity).
Both papers (GFH26a, GFH26b) state their bounds only up to factors polynomial in the input bit length
(`poly(|B|)`), so this model loses nothing relevant to their claims. In particular:
* GFH26a/GFH26b use the "dimension-only arithmetic model", meaning factors polynomial in the
  input encoding length are suppressed. Here those factors appear as an explicit `poly(|B|)`.
-/

noncomputable section

namespace CVPMachine.RAM

/-- Bit length `ℓ(z)` of an integer (with `ℓ(0) = 0`). -/
def bits (z : ℤ) : ℕ := Nat.size z.natAbs

/-- Bit length of an address / register index. -/
def bitsN (a : ℕ) : ℕ := Nat.size a

/-- RAM instructions. Arguments `d a b s` are *direct* cell addresses; `load`/`store` are
indirect through a cell's (nonnegative) value. -/
inductive Instr
  | const (d : ℕ) (z : ℤ)          -- m[d] := z
  | add (d a b : ℕ)                -- m[d] := m[a] + m[b]
  | sub (d a b : ℕ)                -- m[d] := m[a] - m[b]
  | mul (d a b : ℕ)                -- m[d] := m[a] * m[b]
  | ediv (d a b : ℕ)               -- m[d] := m[a] / m[b]  (Int.ediv; x / 0 = 0)
  | emod (d a b : ℕ)               -- m[d] := m[a] % m[b]  (Int.emod)
  | load (d a : ℕ)                 -- m[d] := m[ toNat m[a] ]
  | store (a s : ℕ)                -- m[ toNat m[a] ] := m[s]
  | jmpPos (a : ℕ) (target : ℕ)    -- if m[a] > 0 then pc := target
  | randBit (d : ℕ)                -- m[d] := uniform {0,1}
  | halt
  deriving DecidableEq

/-- A program is a finite list of instructions. -/
abbrev Program := List Instr

/-- Machine state together with the resource counters. -/
structure State where
  pc : ℕ
  mem : ℕ →₀ ℤ
  halted : Bool
  /-- total charged time so far -/
  time : ℕ
  /-- peak space so far -/
  peak : ℕ

/-- Space occupied by a memory: `∑_{m[a] ≠ 0} (ℓ(a) + ℓ(m[a]) + 1)`. -/
def space (m : ℕ →₀ ℤ) : ℕ := m.sum fun a v => bitsN a + bits v + 1

/-- Logarithmic (bit) cost of executing an instruction in memory `m`. -/
def Instr.cost (m : ℕ →₀ ℤ) : Instr → ℕ
  | .const d z => 1 + bitsN d + bits z
  | .add d a b => 1 + bitsN d + bitsN a + bitsN b + bits (m a) + bits (m b)
  | .sub d a b => 1 + bitsN d + bitsN a + bitsN b + bits (m a) + bits (m b)
  | .mul d a b => 1 + bitsN d + bitsN a + bitsN b + (bits (m a) + 1) * (bits (m b) + 1)
  | .ediv d a b => 1 + bitsN d + bitsN a + bitsN b + (bits (m a) + 1) * (bits (m b) + 1)
  | .emod d a b => 1 + bitsN d + bitsN a + bitsN b + (bits (m a) + 1) * (bits (m b) + 1)
  | .load d a => 1 + bitsN d + bitsN a + bits (m a) + bits (m (m a).toNat)
  | .store a s => 1 + bitsN a + bitsN s + bits (m a) + bits (m s)
  | .jmpPos a t => 1 + bitsN a + bitsN t + bits (m a)
  | .randBit d => 1 + bitsN d
  | .halt => 1

/-- Deterministic effect of an instruction (other than `randBit`), returning new pc and memory. -/
def Instr.exec (pc : ℕ) (m : ℕ →₀ ℤ) : Instr → ℕ × (ℕ →₀ ℤ)
  | .const d z => (pc + 1, m.update d z)
  | .add d a b => (pc + 1, m.update d (m a + m b))
  | .sub d a b => (pc + 1, m.update d (m a - m b))
  | .mul d a b => (pc + 1, m.update d (m a * m b))
  | .ediv d a b => (pc + 1, m.update d (m a / m b))
  | .emod d a b => (pc + 1, m.update d (m a % m b))
  | .load d a => (pc + 1, m.update d (m (m a).toNat))
  | .store a s => (pc + 1, m.update (m a).toNat (m s))
  | .jmpPos a t => (if 0 < m a then t else pc + 1, m)
  | .randBit _ => (pc + 1, m)   -- randomness handled in `step`
  | .halt => (pc, m)

/-- Charge an instruction and move to new pc / memory, updating time and peak space. -/
def State.advance (s : State) (c : ℕ) (pc : ℕ) (m : ℕ →₀ ℤ) (halted : Bool) : State :=
  { pc := pc, mem := m, halted := halted, time := s.time + c, peak := max s.peak (space m) }

/-- A fair coin. -/
def coin : PMF Bool := PMF.ofFintype (fun _ => 2⁻¹) (by simp [ENNReal.mul_inv_cancel])

/-- One step of the randomized machine. Halted states (and pc outside the code) are absorbing,
with no further cost. -/
def step (P : Program) (s : State) : PMF State :=
  if s.halted then PMF.pure s else
  match P[s.pc]? with
  | none => PMF.pure { s with halted := true }
  | some .halt => PMF.pure (s.advance (Instr.cost s.mem .halt) s.pc s.mem true)
  | some (.randBit d) =>
      coin.map fun b =>
        let m := s.mem.update d (if b then 1 else 0)
        s.advance (Instr.cost s.mem (.randBit d)) (s.pc + 1) m false
  | some i =>
      let r := i.exec s.pc s.mem
      PMF.pure (s.advance (Instr.cost s.mem i) r.1 r.2 false)

/-- Run for at most `fuel` steps. -/
def run (P : Program) : ℕ → State → PMF State
  | 0, s => PMF.pure s
  | k + 1, s => (step P s).bind (run P k)

/-- Initial state on input memory `m`. -/
def init (m : ℕ →₀ ℤ) : State :=
  { pc := 0, mem := m, halted := false, time := 0, peak := space m }

/-- Probability of an event under a `PMF`. -/
def prob {α : Type*} (p : PMF α) (E : Set α) : ENNReal := p.toOuterMeasure E

end CVPMachine.RAM
