import ExactCVP.ReleasePickScan
import ExactCVP.ReleasePickLoopClocks

/-!
# The complete physical projection-window search

`CVPRelease.PickLoop.text` lowers to the 110 instructions of `program pc`.
It returns live at pc + 110. It doubles from one to the first power of two
at least 2n, computes the cube of the number of doublings, forms N²⁴ by
five multiplications and starts the running power at one. Each iteration
increments the index, multiplies the power once, executes `PickScan.pair`
at offset 31 and saves all five fields on strict improvement. The initial
gap m + 1 makes the first comparison succeed even for a full gap.

* Input cells 200–205 contain numerator base and stride, denominator base
  and stride, m and n. Cells 208 and 209 contain the variance fraction.
  The strided views may overlap. Their words must avoid `writes`, which
  consists of 20–28, 30–37, 40–54, 206, 207 and 256. All may start dirty.
* Output cells 50–54 contain the chosen index, lower cut, upper cut,
  minimum gap and selected R. Cells 44, 45 and 206 contain ℓ, count and N.
  Cell 207 holds the last visited power. The input data are preserved.
* `release` and `release_placed` take the descriptor and two variance words.
  `raw_runs` and `raw_placed` require only sign and separation facts about
  memory. `runs` and `exact_run` allow a caller's larger window.
* `Placed.execution` supplies the exact path, PrefixIn, SameOutside,
  return address and real time sum. `Placed.visits` includes both scan
  schedules, the power and the strict comparison for every visit.
  `Placed.exhaustive` excludes additional calls, and `Placed.prices`
  bounds each address, operand and written value, even for equal writes.
* For B magnitude bits of n, F maximum fraction field bits and A given
  by `PickScan.addrBits`, `Placed.bounds` uses `stepBound m B`,
  `timeBound m F B A`, `wordBound F B A` and `extraBound F B A`.
  The address argument L can always be the return PC.
* `empty_exact`, `full_gap`, `tie_run`, `last_run` and `seven_exact`
  cover empty data, a maximal first gap, ties at different cuts, a last
  winner and 4,867 physical steps at offset seven on unsorted data.
-/

namespace CVPRelease.PickLoop

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open CVP.Parameters (ell)
open PickScan
open ExpLoop (Exact)

variable {m n : ℕ} {d : Arrays} {p : Fraction} {xs : Fin m → ℚ} {s : ℚ}
  {u : Memory} {entry : State}

/-- Composable word-level release. None of the eight argument words
encodes a candidate, a power, a logarithm, a cut, or a score. -/
theorem release (hn : 0 < n) (sep : Apart d m writes)
    (header : WordsAt u 200 [↑d.nb, ↑d.ns, ↑d.db, ↑d.ds, ↑m, ↑n])
    (variance : WordsAt u 208 [p.num, p.den])
    (hx : ∀ r, Represents (view u d m r) (xs r)) (hs : Represents p s) :
    Runs (searchWindow (view u d m) d p n) text u (ticks m n) writes
      (fun v => WordsAt v 50 (resultWords xs s n) ∧ Answer (view u d m) d p xs s n v) :=
  (intrinsic hn sep hx hs (source_of_header header variance)).result
    (fun _ _ ans => ⟨ans.words.1, ans⟩)

/-- An arbitrary live host entry. The same return state works for all
surrounding programs. Both the chosen record and the charged trajectory
are given for this state. The theorem also permits zero variance. -/
theorem release_placed (hn : 0 < n) (sep : Apart d m writes)
    (header : WordsAt entry.mem 200 [↑d.nb, ↑d.ns, ↑d.db, ↑d.ds, ↑m, ↑n])
    (variance : WordsAt entry.mem 208 [p.num, p.den])
    (hx : ∀ r, Represents (view entry.mem d m r) (xs r)) (hs : Represents p s)
    (live : entry.halted = false) :
    ∃ z : State, WordsAt z.mem 50 (resultWords xs s n) ∧
      Answer (view entry.mem d m) d p xs s n z.mem ∧
      ∀ P, At P entry.pc (program entry.pc) → ∀ L, entry.pc+110 ≤ L →
        Placed (view entry.mem d m) d p xs s n P entry z L := by
  obtain ⟨z, ans, go⟩ := placed hn sep hx hs (source_of_header header variance) live
  exact ⟨z, ans.words.1, ans, go⟩

#print axioms text
#print axioms program
#print axioms host
#print axioms fuel
#print axioms resultWords
#print axioms timeBound
#print axioms wordBound
#print axioms exact_run
#print axioms placed
#print axioms all_calls
#print axioms metered
#print axioms raw_runs
#print axioms raw_placed
#print axioms release
#print axioms release_placed
#print axioms seven_exact

end CVPRelease.PickLoop
