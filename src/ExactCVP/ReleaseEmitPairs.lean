import ExactCVP.ReleaseRootPass
import ExactCVP.ReleaseForestBound
import ExactCVP.ReleasePackRows
import ExactCVP.ReleaseEmitPairsWidths

/-!
# Materializing chronological pairs on the signed log-cost RAM

`emitPairs` is one fixed, coin-free LinftySVP text. It visits exactly the
supplied occurrences, in order. Each iteration reads the three raw words
of the next hit, divides the trigger route by D, then walks the left and
right rows in increasing column order. Each signed sum is divided by two
using the machine's Euclidean division. The outputs are ready for reuse
as a row-major signed table and a parallel array of nonnegative words.

## Entry memory

* Registers 210 through 218 hold u, n, h, X base, R base, hit base, D,
  output row base and output route base, respectively. They all survive.
  The register bank uses scratch 20 through 33 and control cell 256.
* `Input` requires u rows of n signed words, u route words and exactly
  `Middle.words hs`, where h is the length of hs. No sentinel, sorted
  IDs, keys, uniqueness, parity condition or unvisited pairs are needed.
* `Layout` requires high bases and bounded exclusive ends. Each output
  is disjoint from every input and the other output. Their lengths are
  h*n and h. The three read-only arrays may overlap if their values agree.
  There are no initial conditions on the output words or scratch cells.

## Contracts

* `emitPairs_exact`, `emitPairs_run` and `physical` give the exact execution,
  library contract and arbitrary placement. `emitPairs_spec` spells out the
  principal fields at the same physical return state. `Result.words` and
  `Result.raw` give the list and entry-memory interpretations.
* `after_middle` and `after_root` accept the completed pass in the actual
  entry memory. The ordinary emitter descriptors must already be supplied.
  The root specialization does not require h ≤ u. `last_digit_run` covers
  routes with no remaining digits.
* `schedule_order`, `store_exactly_once` and `Physical.untouched` describe
  every indirect operation and exclude access to unused high memory.
* There are 45 instructions in the fragment and 7 + h*(27 + 13*n)
  instructions executed. The operand allowance is the maximum of w,
  the unsigned route width and the divisor width, plus the automatic
  address allowance and two bits. `physical_auto` and `auto_run` choose
  this envelope given only the coefficient bound. `common_price` gives
  the quadratic instruction price for a single shared payload width.

## Check order

Use the ReleaseEmitPairs stem with Code, Local, Trace, Memory, Column,
Row, Read, Route, Body, Run, Order, Access, Result, Footprint, Placed,
Stores, Boundary, Widths and Tests, followed by this entry.
-/

namespace CVPRelease.EmitPairs

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVP.IntegerAveraging Chronology

variable {W : Window} {p : Bases} {u n w b D L : ℕ}
    {X : Fin u → Vec n} {R : Fin u → ℕ} {hs : List (Hit u)}
    {P : LinftySVP.Algorithm.Program} {s : LinftySVP.Algorithm.State}

/-- Caller-facing statement with the concrete instruction count, signed
coordinates, route words, actual price and prefix bounds. The Runs witness
is pinned to the very memory that the caller sees on return. -/
theorem emitPairs_spec (lay : Layout W p u n hs.length) (data : Input p X R hs D s.mem)
    (pos : 0 < D) (hx : ∀ i j, (X i j).natAbs.size ≤ w) (hr : ∀ i, (R i).size ≤ b)
    (wide : max w (max b D.size) ≤ W.width) (live : s.halted = false)
    (code : LinftySVP.Algorithm.Structured.At P s.pc (program s.pc)) (limit : s.pc+45 ≤ L) :
    let h := hs.length
    let k := 7 + h*(27+13*n)
    let A := (max W.hi L).size
    let B := max w (max b D.size)
    ∃ z : LinftySVP.Algorithm.State,
      LinftySVP.Algorithm.run P k s = PMF.pure z ∧ z.pc = s.pc+45 ∧ z.halted = false ∧
      (∀ i : Fin h, let t := hs.get i
        (∀ j : Fin n, z.mem (p.outX+i.val*n+j.val) = (X t.2.1 j + X t.2.2 j) / 2) ∧
        z.mem (p.outR+i.val) = ((R t.1 / D : ℕ) : ℤ)) ∧
      Runs W emitPairs s.mem k (writes p n h) (fun v => v = z.mem ∧ Result p X R hs D w b v) ∧
      SameOutside (writes p n h) s.mem z.mem ∧ PrefixIn emitPairs s.mem k (writes p n h) ∧
      WritePrefix P s k (writes p n h) ∧
      (∀ j ≤ k, ∀ v ∈ (LinftySVP.Algorithm.run P j s).support,
        Preserved p u n h s.mem v.mem ∧ Input p X R hs D v.mem) ∧
      ReadBound P s p n hs ∧ Chunks.Follows P s (schedule p X R hs D) ∧
      LinftySVP.Algorithm.LinkedBounds.PrefixBounds P s k W.hi (B+A+2) ∧
      k ≤ 27*((n+1)*h+1) ∧ z.time ≤ s.time + (1+3*A+(B+A+3)^2)*k := by
  have budget : payload w b D ≤ W.width := by rw [payload_eq]; exact wide
  obtain ⟨z, path⟩ := physical lay data pos ⟨hx, hr⟩ budget live code limit
  dsimp only
  rw [← path.exactCount]
  have ret := path.returned
  refine ⟨z, ret.span.run, ret.pc, ret.live, ret.value.read, path.sameRun, ret.frame, ret.prefixIn,
    ret.writes, path.saved, path.reads, path.observed, ?_, path.bound, ?_⟩
  · rw [← payload_eq]
    exact path.tight.prefix
  · rw [← price_formula]
    exact path.charge

#print axioms emitPairs
#print axioms program
#print axioms emitPairs_clean
#print axioms emitPairs_size
#print axioms rows
#print axioms routes
#print axioms ticks
#print axioms payload
#print axioms routeBits
#print axioms logCharge
#print axioms rate
#print axioms emitPairs_exact
#print axioms emitPairs_run
#print axioms emitPairs_placed
#print axioms physical
#print axioms physical_auto
#print axioms emitPairs_spec
#print axioms Result.read
#print axioms Result.raw
#print axioms Result.words
#print axioms Result.widths
#print axioms Result.route_digit
#print axioms after_middle
#print axioms after_root
#print axioms schedule_order
#print axioms indirect_safe
#print axioms store_exactly_once
#print axioms Physical.untouched
#print axioms Physical.time_bound
#print axioms common_price
#print axioms empty_placed
#print axioms zero_columns
#print axioms repeated_run
#print axioms last_digit_run

end CVPRelease.EmitPairs
