module

public import Mathlib

@[expose] public section


/-!
# GDD26: the randomized word RAM (Appendix C.1.1)

This file formalizes the computational model of

> *Gaussian Difference Dynamics: Breaking the 2^{n/2} Barrier for SVP and DGS* (GDD26),

in which all its resource bounds are stated. The paper's definition, quoted verbatim from
Appendix C.1.1 ("Computational model"):

> A randomized word RAM uses independent uniform bits and word size w = Θ(n + log(B + f + 2)),
> with a constant large enough for all addresses. Here B is binary input length and f is an
> accuracy parameter when present. Multiword arithmetic is charged. No elementary function,
> rotation, or prescribed real probability coin has unit cost. Lattice coordinates, quotient
> labels, membership, and squared norms are exact rational data. […] Time counts word
> operations. Space counts bits, including vectors, IDs, seeds, indices, code descriptions,
> output, and temporary storage. The same leading exponents hold on a bit cost random-access
> machine. […] Every loop, list, dictionary, numerical call, and work counter has a
> deterministic cap. […] Bounds hold on every execution.

and from §1.2: "All stated resource bounds hold on every execution of a randomized word RAM,
including random bits and finite arithmetic. We suppress polynomial factors in the binary
input length B and the accuracy parameter f, when present."

## How each clause is modelled
* **Word size.** The machine is parameterized by `w`. Every cell holds a natural number
  `< 2^w` (`Word w`); all arithmetic results are reduced mod `2^w`, and `addCarry`/`mulHigh`
  return the high word, so multiword arithmetic must be programmed and is charged per word
  operation. The size `w = Θ(n + log(B + f + 2))` is `wordSize cw n B f = cw * (n + clog₂(B+f+2))`.
  The headline statements quantify `∃ cw ≥ 1`: the algorithm designer picks the
  constant, which is the paper's "with a constant large enough for all addresses".
* **Addresses.** Indirect `load`/`store` use scaled-index addressing `sc * m[a] + o` with
  program constants `sc, o` (the standard base+index·scale addressing mode; unit cost). A
  program therefore reaches only `O(2^w)` cells through data. Direct addresses are program
  constants. Scaled indexing makes programs relocatable (memory interleaving), which is used
  to inline subroutines (the `GDD26/Compose*.lean` files).
* **Instruction set (unit cost).** `const`, `add`, `addCarry`, `sub` (truncated), `mul`,
  `mulHigh`, `div`, `mod` (Nat conventions: `x/0 = 0`, `x%0 = x`), `lt` (comparison),
  `load`, `store`, `jnz` (conditional jump), `randBit` (one independent uniform bit), and
  `halt`. An extra `oracle` instruction exists only for stating oracle reductions
  (slide reduction relative to an SVP oracle); headline algorithms must be `OracleFree`. This is a
  standard transdichotomous word RAM. There are no unit-cost elementary functions or real
  coins: non-dyadic probabilities have to be implemented from bits, as the paper requires.
* **Time** is the number of executed instructions ("time counts word operations").
* **Space** is in bits: `w × (number of cells in the address range used)`, i.e.
  `w * (1 + largest address holding a nonzero word)`, maximized over the run. Counting the
  whole address range, not just the nonzero cells, is conservative. It includes input,
  output and temporaries, as the paper requires.
* **Randomness / every execution.** `step` is a `PMF`. The resource bounds of the theorems
  are required for **every** state in the support (every coin sequence), which is the
  paper's "on every execution". Deterministic caps are therefore needed, as the paper says.
* The "bit cost RAM" remark in the paper is not formalized; it is not needed for the
  statements.
-/

noncomputable section

namespace CvprFasterSVP.GDD26.WordRAM

/-- Word-RAM instructions. Arguments `d a b` are direct cell addresses (program constants). -/
inductive Instr
  | const (d v : ℕ)            -- m[d] := v mod 2^w
  | add (d a b : ℕ)            -- m[d] := (m[a] + m[b]) mod 2^w
  | addCarry (d a b : ℕ)       -- m[d] := (m[a] + m[b]) / 2^w   (carry out)
  | sub (d a b : ℕ)            -- m[d] := m[a] - m[b]  (truncated at 0)
  | mul (d a b : ℕ)            -- m[d] := (m[a] * m[b]) mod 2^w  (low word)
  | mulHigh (d a b : ℕ)        -- m[d] := (m[a] * m[b]) / 2^w    (high word)
  | div (d a b : ℕ)            -- m[d] := m[a] / m[b]  (0 if m[b] = 0)
  | mod (d a b : ℕ)            -- m[d] := m[a] % m[b]  (m[a] if m[b] = 0, Nat convention)
  | lt (d a b : ℕ)             -- m[d] := if m[a] < m[b] then 1 else 0
  | load (d a sc o : ℕ)        -- m[d] := m[sc * m[a] + o]   (scaled-index addressing)
  | store (a sc o v : ℕ)       -- m[sc * m[a] + o] := m[v]
  | jnz (a target : ℕ)         -- if m[a] ≠ 0 then pc := target
  | randBit (d : ℕ)            -- m[d] := uniform {0,1}
  | oracle (a : ℕ)             -- oracle call on the bit string stored at address m[a]
  | halt
  deriving DecidableEq

/-- A program is a finite list of instructions. -/
abbrev Program := List Instr

/-- A program is deterministic if it never draws random bits. -/
def Program.Deterministic (P : Program) : Prop := ∀ i ∈ P, ∀ d, i ≠ .randBit d

/-- A plain (oracle-free) program never calls the oracle. All algorithms in the headline
theorems are oracle-free; oracle programs are only used to state black-box reductions such
as slide reduction (ALNS20) relative to an SVP oracle. -/
def Program.OracleFree (P : Program) : Prop := ∀ i ∈ P, ∀ a, i ≠ .oracle a

/-- An oracle maps a query bit string to an answer bit string. -/
abbrev Oracle := List Bool → List Bool

/-- Machine state: program counter, memory, halting flag, elapsed time (instructions executed),
and peak space in bits. -/
structure State where
  pc : ℕ
  mem : ℕ →₀ ℕ
  halted : Bool
  time : ℕ
  peak : ℕ

/-- Number of cells in the used address range: `1 + max {a | m a ≠ 0}` (0 for empty memory). -/
def usedCells (m : ℕ →₀ ℕ) : ℕ := m.support.sup (· + 1)

/-- Space in bits of a memory for word size `w`. -/
def spaceBits (w : ℕ) (m : ℕ →₀ ℕ) : ℕ := w * usedCells m

/-- Effect of a non-random, non-halting instruction: new pc and memory. -/
def Instr.exec (w pc : ℕ) (m : ℕ →₀ ℕ) : Instr → ℕ × (ℕ →₀ ℕ)
  | .const d v => (pc + 1, m.update d (v % 2 ^ w))
  | .add d a b => (pc + 1, m.update d ((m a + m b) % 2 ^ w))
  | .addCarry d a b => (pc + 1, m.update d ((m a + m b) / 2 ^ w))
  | .sub d a b => (pc + 1, m.update d (m a - m b))
  | .mul d a b => (pc + 1, m.update d ((m a * m b) % 2 ^ w))
  | .mulHigh d a b => (pc + 1, m.update d ((m a * m b) / 2 ^ w))
  | .div d a b => (pc + 1, m.update d (m a / m b))
  | .mod d a b => (pc + 1, m.update d (m a % m b))
  | .lt d a b => (pc + 1, m.update d (if m a < m b then 1 else 0))
  | .load d a sc o => (pc + 1, m.update d (m (sc * m a + o)))
  | .store a sc o v => (pc + 1, m.update (sc * m a + o) (m v))
  | .jnz a t => (if m a ≠ 0 then t else pc + 1, m)
  | .randBit _ => (pc + 1, m)
  | .oracle _ => (pc + 1, m)   -- handled in `step`
  | .halt => (pc, m)

/-- A fair coin. -/
def coin : PMF Bool := PMF.ofFintype (fun _ => 2⁻¹) (by simp [ENNReal.mul_inv_cancel])

/-- Advance by one unit-cost instruction, updating time and peak space. -/
def State.advance (w : ℕ) (s : State) (pc : ℕ) (m : ℕ →₀ ℕ) (halted : Bool) : State :=
  { pc := pc, mem := m, halted := halted, time := s.time + 1,
    peak := max s.peak (spaceBits w m) }

/-- The bit string stored at address `p`: length in cell `p`, bits in cells `p+1, …`. A cell
that is not `0` is read as `1`. -/
def readBitsAt (m : ℕ →₀ ℕ) (p : ℕ) : List Bool :=
  (List.range (m p)).map fun i => m (p + 1 + i) ≠ 0

/-- Write a bit string at address `p` (length, then bits). -/
def writeBitsAt (m : ℕ →₀ ℕ) (p : ℕ) (x : List Bool) : ℕ →₀ ℕ :=
  ((List.range x.length).foldl (fun m' i => m'.update (p + 1 + i) (if x.getD i false then 1 else 0))
    m).update p x.length

/-- One step of the randomized word RAM with word size `w` and oracle `O`. Halted states are
absorbing and cost nothing further. A program counter outside the code halts (at no charge).
An `oracle a` instruction replaces the query string at address `m[a]` by `O query`, at time
cost `1 + |query| + |answer|` (reading the query and writing the answer). -/
def stepO (w : ℕ) (O : Oracle) (P : Program) (s : State) : PMF State :=
  if s.halted then PMF.pure s else
  match P[s.pc]? with
  | none => PMF.pure { s with halted := true }
  | some .halt => PMF.pure (s.advance w s.pc s.mem true)
  | some (.randBit d) =>
      coin.map fun b => s.advance w (s.pc + 1) (s.mem.update d (if b then 1 else 0)) false
  | some (.oracle a) =>
      let p := s.mem a
      let q := readBitsAt s.mem p
      let ans := O q
      let m := writeBitsAt s.mem p ans
      PMF.pure { s.advance w (s.pc + 1) m false with time := s.time + 1 + q.length + ans.length }
  | some i =>
      let r := i.exec w s.pc s.mem
      PMF.pure (s.advance w r.1 r.2 false)

/-- Run with oracle `O` for at most `fuel` steps. -/
def runO (w : ℕ) (O : Oracle) (P : Program) : ℕ → State → PMF State
  | 0, s => PMF.pure s
  | k + 1, s => (stepO w O P s).bind (runO w O P k)

/-- The trivial oracle (answers the empty string); used for oracle-free programs. -/
def noOracle : Oracle := fun _ => []

/-- One step of an oracle-free program. -/
def step (w : ℕ) (P : Program) (s : State) : PMF State := stepO w noOracle P s

/-- Run for at most `fuel` steps. -/
def run (w : ℕ) (P : Program) (fuel : ℕ) (s : State) : PMF State := runO w noOracle P fuel s

/-- Initial state on input memory `m`. -/
def init (w : ℕ) (m : ℕ →₀ ℕ) : State :=
  { pc := 0, mem := m, halted := false, time := 0, peak := spaceBits w m }

/-! ### Bit-string input and output convention

Inputs are binary strings (`List Bool`) of length `B` (the paper's "binary input length").
The input memory holds `B` in cell `0` and bit `i` (as a word `0/1`) in cell `1 + i`.
At halting, the output is read the same way: cell `0` holds its length `ℓ` and cells
`1, …, ℓ` hold its bits. A cell that is not `0` or `1` is read as `1`. -/

/-- Memory image of a bit string. -/
def loadInput (x : List Bool) : ℕ →₀ ℕ :=
  Finsupp.single 0 x.length +
    ∑ i : Fin x.length, Finsupp.single (1 + (i : ℕ)) (if x[i] then 1 else 0)

/-- The output bit string of a (halted) memory. -/
def readOutput (m : ℕ →₀ ℕ) : List Bool :=
  (List.range (m 0)).map fun i => m (1 + i) ≠ 0

/-- Output distribution of program `P` on bit-string input `x`, word size `w`, after `fuel`
steps. -/
def exec (w : ℕ) (P : Program) (x : List Bool) (fuel : ℕ) : PMF State :=
  run w P fuel (init w (loadInput x))

end CvprFasterSVP.GDD26.WordRAM
