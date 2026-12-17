module

public import CvprLinfty.Algorithm.Specification
public import CvprLinfty.Layered.Enumeration.Specification
public import CvprVendor.GDD26.WordRAM

@[expose] public section


/-! # Word-RAM statements of the two main theorems

The paper, §1.1 "Formal verification": the verified log-cost programs, compiled to a
randomized word RAM with `w = Θ(n + log bits(B))`-bit words, keep their output
distributions and their `Õ(3ⁿ)` time and space bounds. `InfinitySVPSpec` and
`AllShortestSpec` state the two theorems directly on the word RAM; the relational
`CompiledOutputLawSpec` states that compilation preserves the output law.

* Machine: `CvprFasterSVP.GDD26.WordRAM`. Instructions cost one step, programs may draw
  random bits, and oracle instructions are excluded (`Program.OracleFree`). Space is
  dense and in bits: `peak` is the maximum over the run of `w · usedCells`.
* Word size: `wordSize c n S = c · (n + Nat.size S + 1)`, with `S` the binary input
  length. The constant `c` is chosen together with `C` and `k`, after the program and
  before the input.
* Input and output are bit strings (`loadInput`, `readOutput`). Legality and success
  use exactly the decoders of the log-cost specifications: `decodeVec` for
  Theorem 1.1 and `decodeVectorList` for Theorem 1.2.
* Every execution halts within `C·3ⁿ·(n+S+1)^k` word instructions and bits, as in the
  log-cost specifications; only optimality is probabilistic. -/

noncomputable section
namespace CvprLinfty.Layered.WordRAMSpec

open CvprLinfty.Algorithm
open CvprFasterSVP.GDD26.WordRAM (exec readOutput)

/-- A word-RAM program (named to avoid the log-cost `Algorithm.Program`). -/
abbrev WProgram := CvprFasterSVP.GDD26.WordRAM.Program

/-- The word size `Θ(n + log bits(B))`; `c` is part of the constructed algorithm. -/
def wordSize (c n S : ℕ) : ℕ := c * (n + Nat.size S + 1)

/-- On the same execution law: probability that the run halted with an output in `Good`. -/
def outputProb (w : ℕ) (Q : WProgram) (x : List Bool) (fuel : ℕ)
    (Good : List Bool → Prop) : ENNReal :=
  (exec w Q x fuel).toOuterMeasure {t | t.halted = true ∧ Good (readOutput t.mem)}

/-! ## Theorem 1.1: one shortest vector -/

def LegalVector {n : ℕ} (B : RationalBasis n) (out : List Bool) : Prop :=
  ∃ v, CvprFasterSVP.GDD26.decodeVec n out = some v ∧ v ∈ lattice B ∧ v ≠ 0

/-! ## Theorem 1.2: all shortest vectors -/

end CvprLinfty.Layered.WordRAMSpec
