import ExactCVP.Base
import ExactCVP.ReleasePrefixChecks

/-!
# Projection table preprocessing

`CVPRelease.Prefix.prefixText` builds an inclusive array in one pass and retains
its total. `gapText` computes a signed minimum from RAM and writes the nonnegative
gaps in a second pass. Both fixed texts can be placed at an arbitrary caller PC.

The read-only descriptor is 200 = input base, 201 = output base, 202 = length.
All registers 200 through 255 are protected. Scratch 20 through 24 holds the
count, index, one, effective address and loaded word. Register 25 holds the total
or current gap, 26 holds the minimum, and 27 holds the signed comparison.
The compiler uses 256. The two buffers begin above 257, may occur in either
order, and have disjoint half-open ranges. No workspace buffer is needed.

Use `prefix_run` or `gap_run` for composition, and `prefix_placed` or `gap_placed`
to expose the actual return, time and write trace. `PrefixResult.tickets`
describes every ticket on that same output. `prefix_then` charges the build once
before a caller-supplied continuation. The signed pass also exposes `minimum_run`
and `subtract_run` separately.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered.Main
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Prefix

/-- Static lengths in the caller's instruction stream, independent of both arrays. -/
theorem text_sizes :
    (lowered prefixText).size = 16 ∧ (lowered minimumText).size = 18 ∧
    (lowered subtractText).size = 15 ∧ (lowered gapText).size = 33 := by decide

/-- Direct linear bounds in the number of input words plus one. -/
theorem linear_costs (n : ℕ) :
    prefixCost n ≤ 10 * (n+1) ∧ gapCost n ≤ 21 * (n+1) := by
  unfold prefixCost gapCost
  omega

/-- The physical frame is contained in the library scratch bank and destination. -/
theorem writes_subset (q n : ℕ) : writes q n ⊆ temps ∪ rg q n := by
  intro a ha
  rw [mem_writes] at ha
  rw [Finset.mem_union, mem_temps, mem_rg]
  omega

/-- The signed input budget amounts exactly to a magnitude bound on each element. -/
theorem costBits_le_iff {xs : List ℤ} {b : ℕ} :
    costBits xs ≤ b ↔ ∀ x ∈ xs, x.natAbs < 2^b := by
  constructor
  · exact fun h _ hx => Nat.size_le.mp ((le_costBits hx).trans h)
  · induction xs with
    | nil => exact fun _ => Nat.zero_le _
    | cons a xs ih =>
      intro all
      apply max_le
      · exact Nat.size_le.mpr (all a List.mem_cons_self)
      · exact ih (fun x hx => all x (List.mem_cons_of_mem _ hx))

/-- Bounds on the actual returned data, independent of physical address size. -/
theorem PrefixResult.data_bits {m u : Memory} {p q b : ℕ} {ws : List ℕ}
    (r : PrefixResult m p q ws u) (bounded : ∀ a ∈ ws, a < 2^b) :
    bits (u 25) ≤ b + addressBits ws.length ∧
    ∀ i < ws.length, bits (u (q+i)) ≤ b + addressBits ws.length := by
  rw [r.total]
  refine ⟨total_bits bounded, ?_⟩
  intro i hi
  rw [r.cell hi]
  exact mass_bits bounded (i+1)

/-- The signed minimum fits the original budget. One extra bit covers all gaps. -/
theorem GapResult.data_bits {u : Memory} {p q : ℕ} {xs : List ℤ} {ne : xs ≠ []}
    (r : GapResult p q xs ne u) :
    bits (u 26) ≤ costBits xs ∧ ∀ i < xs.length, bits (u (q+i)) ≤ costBits xs + 1 := by
  rw [r.minimum]
  refine ⟨le_costBits (List.min_mem ne), ?_⟩
  intro i hi
  rw [r.cell hi]
  exact gap_bits ne (List.getElem_mem hi)

#print axioms prefixText
#print axioms minimumText
#print axioms subtractText
#print axioms gapText
#print axioms prefix_clean
#print axioms minimum_clean
#print axioms subtract_clean
#print axioms gap_clean
#print axioms text_sizes
#print axioms linear_costs
#print axioms writes_subset
#print axioms costBits_le_iff
#print axioms PrefixResult.data_bits
#print axioms GapResult.data_bits
#print axioms scan_run
#print axioms mass_bits
#print axioms total_bits
#print axioms prefix_run
#print axioms minimum_run
#print axioms subtract_run
#print axioms gap_run
#print axioms gaps_bounded
#print axioms PrefixResult.cell
#print axioms PrefixResult.last
#print axioms PrefixResult.monotone
#print axioms PrefixResult.ticket_iff
#print axioms PrefixResult.tickets
#print axioms PrefixResult.positive_weight
#print axioms GapResult.cell
#print axioms GapResult.nonnegative
#print axioms GapResult.ties
#print axioms GapResult.order
#print axioms GapResult.has_zero
#print axioms prefix_then
#print axioms prefix_placed
#print axioms gap_placed
#print axioms Returned.readOnly
#print axioms Boundary.zeros
#print axioms Boundary.singleton
#print axioms Boundary.plateau
#print axioms Boundary.negativeTies
#print axioms Boundary.negativeSingleton
#print axioms Boundary.rejectedLayouts

end CVPRelease.Prefix
