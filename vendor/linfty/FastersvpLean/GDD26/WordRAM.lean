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
  `mulHigh`, `div`, `mod` (Nat semantics: `x/0 = 0`, `x%0 = x`), `lt` (comparison),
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

namespace FasterSVP.GDD26.WordRAM

/-! ### Bit-string input and output convention

Inputs are binary strings (`List Bool`) of length `B` (the paper's "binary input length").
The input memory holds `B` in cell `0` and bit `i` (as a word `0/1`) in cell `1 + i`.
At halting, the output is read the same way: cell `0` holds its length `ℓ` and cells
`1, …, ℓ` hold its bits. A cell that is not `0` or `1` is read as `1`. -/

end FasterSVP.GDD26.WordRAM
