import ExactCVP.ReleaseIntegerTable
import ExactCVP.ReleasePrefix
import ExactCVP.ReleaseWeighAllResident
import ExactCVP.ReleaseWeighAllDirty

/-!
# Deterministic integer categorical preprocessing

* `text` scans the scores once for a minimum, scans again to call
  `IntegerTable.rowText` on each row and stores the returned weights.
  `runs`, `resident_runs` and `rational_runs` expose the Compose contract.
* `fullText` also installs the three registers needed by `Prefix.prefixText`,
  builds the inclusive cumulative array and retains its total in 25.
  `full_runs` and `rational_full_runs` are its Compose contracts.
* `placed`, `full_placed` and `release` share the count, physical writes,
  prefix frames, price trace, peak bound and answer at an arbitrary PC.
  `Charged.runs` extracts the Compose witness with those very steps.

The entry ABI uses 210 for b, 217 and 218 for the positive scale numerator
and denominator, 220 for a, 221 for N and 222 for d. Only the cumulative
version needs c in 223. At a+2*i and a+2*i+1 are a signed numerator and a
positive denominator. Output bases d and c each address N consecutive words.
All arrays start above 257, are pairwise disjoint, and fit in the window.
The order is unrestricted. The input may contain arbitrary common factors.

Registers 32 through 36 hold the count, index, one and two effective addresses.
The current pair occupies 213 and 214. The observed minimum remains in 215
and 216. The row uses 211 and 212 for its unreduced exponent and returns in
20. The complete low write frame is 20 through 36, 47 and 48, 200 through
203, 211 through 216 and the control cell 256. No workspace array is used.

The rational interpretations `Fraction.value`, `scoreAt` and `scaleAt` are
specification functions. Neither physical program performs rational
normalization. Only the original integer fields are used in the arithmetic.

The width in `width_eq` is quartic in 2*w+t+1+b. In `Priced` the address
width covers the last exclusive array end and the absolute return PC.
The unit charge is quadratic in the combined width. See `ticks` and
`fullTicks` for the two linear instruction budgets.

Dependency order after the supplied imports is Row, Coin, Fraction, RawRow,
Read, Scan, Compare, Minimum, Store, Table, Prefix, Full, Trace, Placed,
Cost, Rational, Equal, Boundary, Dirty, Resident, then this file.
-/

namespace CVPRelease.WeighAll

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits ratBits_le)
open IntegerTable (build rowText rowWrites RowInputs coinWidth)
open Suffix (minimum lookup)

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {W : Window} {P : Program} {s : State} {a d c N b w t : ℕ}

/-- From resident signed pairs alone, with no entry constraint on any writable
word. The same actual instruction trace establishes both arrays, their frame,
the exact elapsed charge, and the peak guarantee. -/
theorem release (layout : FullLayout W a d c N) (wide : width w t b ≤ W.width)
    (hN : 0 < N) (hb : 0 < b) (r : Resident s.mem a d N b w t)
    (addr : s.mem 223 = (c : ℤ)) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered fullText) s.pc)) :
    let v : Fin N → ℚ := scoreAt s.mem a
    let Q := scaleAt s.mem
    let T := build v hN Q b
    let E := fullWrites d c N
    ∃ (z : State) (n : ℕ), n ≤ N * (201*b+572) + 23 ∧
      run P n s = PMF.pure z ∧ z.pc = s.pc + 184 ∧ z.halted = false ∧
      Steps W fullText s.mem z.mem n ∧ PrefixIn fullText s.mem n E ∧
      SameOutside E s.mem z.mem ∧ WritePrefix P s n E ∧
      (∀ j ≤ n, ∀ y ∈ (run P j s).support,
        SameOutside E s.mem y.mem ∧ HighFrame s.mem (rg d N ∪ rg c N) y.mem ∧
        (∀ k, a ≤ k → k < a+2*N → y.mem k = s.mem k) ∧
        (∀ k, k = 210 ∨ 217 ≤ k ∧ k ≤ 223 → y.mem k = s.mem k)) ∧
      (∃ i : Fin N, z.mem 215 = s.mem (a+2*i.val) ∧ z.mem 216 = s.mem (a+2*i.val+1) ∧
        v i = minimum v hN) ∧
      (∀ i : Fin N, z.mem (d+i.val) = (lookup T i : ℤ) ∧
        z.mem (c+i.val) = (((weights T).take (i.val+1)).sum : ℤ)) ∧
      z.mem 25 = (Suffix.total T : ℤ) ∧ z.mem (c+(N-1)) = z.mem 25 ∧
      2^b ≤ Suffix.total T ∧ Suffix.total T ≤ N*2^b ∧
      (∀ k < Suffix.total T, ∃! i, Prefix.TicketCell z.mem c N k i) ∧
      LinkedBounds.PrefixBounds P s n W.hi (W.env (s.pc+184)).width ∧
      (∃ q op, GaussRAM.PriceTrace P s z n q op ∧
        z.time = s.time + ∑ j ∈ Finset.range n, instructionCost (q j).mem (op j)) ∧
      z.peak ≤ max s.peak (space s.mem + 2 * (z.time - s.time)) ∧
      z.time ≤ s.time + W.unit (s.pc+184) * n ∧
      Priced (fullEnd a d c N) w t b fullText s z (fullTicks N b) := by
  intro v Q T E
  obtain ⟨xs, scale, input, hQ, hv, ht⟩ := r.decode
  obtain ⟨z, n, cert, price⟩ := full_placed layout wide hN hQ hv ht hb input addr live code
  obtain ⟨path, wr, during, trace, peak, cost⟩ := cert.placed P code
  have span := (cost (s.pc+184) le_rfl).1
  have result := cert.result
  have table := result.table.materialized input
  have same : build (values xs) hN scale.value b = T := by
    rw [input.read.1, input.read.2]
  have bounds := IntegerTable.total_bounds (values xs) hN scale.value b hQ
  rw [same] at bounds
  refine ⟨z, n, cert.count, path, cert.pc, cert.live, cert.steps, cert.written, cert.frame, wr,
    ?_, table.observed, ?_, ?_, result.last, bounds.1, bounds.2, ?_,
    span.prefix, trace, peak, span.time, price⟩
  · intro j hj y hy
    obtain ⟨fr, _, high⟩ := during j hj y hy
    have dst := layout.dst
    have cum := layout.cumulative
    have low := layout.high
    have sep := layout.separated
    have sep' := layout.srcApart
    unfold apart at sep sep'
    refine ⟨fr, high, ?_, ?_⟩
    · intro k left right
      apply high k (by omega)
      simp only [Finset.mem_union, mem_rg]
      omega
    · intro k reg
      apply fr
      simp only [fullWrites, Finset.mem_union, mem_writes, mem_rg]
      omega
  · intro i
    exact ⟨table.cell i, by rw [← same]; exact result.cell i⟩
  · rw [← same]
    exact result.total
  · rw [← same]
    exact fun _ hk => result.tickets hk

-- Fixed physical programs, and the two imported subroutines.
#print axioms IntegerTable.rowText
#print axioms Prefix.prefixText
#print axioms minimumText
#print axioms fillText
#print axioms text
#print axioms fullText
#print axioms width
#print axioms ticks
#print axioms fullTicks
#print axioms unitCost

-- Numerical, execution, and boundary guarantees.
#print axioms row_exact
#print axioms row_runs
#print axioms coin_eq
#print axioms raw_row_exact
#print axioms minimum_run
#print axioms fill_run
#print axioms runs
#print axioms full_runs
#print axioms rational_runs
#print axioms rational_full_runs
#print axioms resident_runs
#print axioms placed
#print axioms full_placed
#print axioms release
#print axioms Boundary.singleton
#print axioms Boundary.all_equal
#print axioms Boundary.mixed_run
#print axioms Boundary.dirty_execution

end CVPRelease.WeighAll
