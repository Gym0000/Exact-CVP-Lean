import ExactCVP.ReleaseFlexBucketRun

/-! # Count and workspace bounds, including the actual indirect store targets -/

namespace CVPRelease.FlexBucket

open CVP.Recombination (Draw)
open Spec (Coeff)
open LinftySVP.Algorithm (Memory State Program run WellFormed peak_le_initial_plus_twice_elapsed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (writeTarget)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Pilot

variable {n k : ℕ} {φ : Draw k n} {xs : List (Coeff n)} {p Q steps : ℕ}
  {t v : State} {P : Program}

/-- Static bounds on the full scan, the gated length, and the complete
allowed write set including low registers and the control cell. -/
structure Bounds (p Q : ℕ) (φ : Draw k n) (xs : List (Coeff n)) : Prop where
  full : (TileRows.hashPairs φ xs).length ≤ xs.length * xs.length
  sent : emitted Q φ xs ≤ min (xs.length * xs.length) Q
  cardinality : (request p Q φ xs).Writes.card =
    185 + 4*xs.length + 4*2^k + 2*emitted Q φ xs
  cells : (request p Q φ xs).Writes.card ≤ 185 + 8*xs.length + 2*emitted Q φ xs
  buffer : LabelMaterial.Buffer (request p Q φ xs).win (request p Q φ xs).out (emitted Q φ xs*2)
  high : ∀ a ∈ (request p Q φ xs).Writes, 256 < a →
    (request p Q φ xs).l ≤ a ∧ a < (request p Q φ xs).out+2*emitted Q φ xs ∧
    a ≠ (request p Q φ xs).out-1

theorem bounds (hu : 0 < xs.length) (hk : k = Nat.log 2 xs.length) (hp : 258 ≤ p) :
    Bounds p Q φ xs := by
  have good : R.Good xs.length k := ⟨hu,hk⟩
  constructor
  · exact count_bound φ xs
  · rw [← emitted_eq p]
    exact (request p Q φ xs).emitted_le
  · rw [← emitted_eq p]
    exact (request p Q φ xs).writes_card hp
  · rw [← emitted_eq p]
    exact (request p Q φ xs).writes_bound good hp
  · rw [← emitted_eq p]
    exact (request p Q φ xs).payload_buffer good hp
  · rw [← emitted_eq p]
    exact fun _ hit ha => Batch.high_write _ ha hit

namespace Paid
variable (d : Paid p Q φ xs P t v steps)
include d

/-- This covers writes even when a store happens to leave a value unchanged. -/
theorem no_spill :
    ∀ i < steps, ∀ y ∈ (run P i t).support, y.halted = false →
      ∀ op, P[y.pc]? = some op → ∀ a, writeTarget y.mem op = some a → 256 < a →
        (request p Q φ xs).l ≤ a ∧ a < (request p Q φ xs).out + 2*emitted Q φ xs ∧
          a ≠ (request p Q φ xs).out-1 := by
  rw [← emitted_eq p]
  exact fun i hi y hy live op fetch a hit ha =>
    Batch.high_write _ ha (d.returned.writes i hi y hy live op fetch a hit)

/-- If no pair is emitted, the output may hold arbitrary caller data.
Even the cell before the output is protected at every intermediate time. -/
theorem empty_frame (hp : 258 ≤ p) (empty : emitted Q φ xs = 0) :
    ∀ i ≤ steps, ∀ y ∈ (run P i t).support, ∀ a, (request p Q φ xs).out-1 ≤ a →
      y.mem a = t.mem a := by
  have lo := (request p Q φ xs).low_l hp
  have sep := (request p Q φ xs).out_eq
  intro i hi y hy a ha
  exact (d.pre i hi y hy).high a (by omega) (by omega)

/-- On rejection the comparison still reports the full count and no
prefix disturbs the caller's payload. -/
theorem rejection (hp : 258 ≤ p) (excess : Q < (TileRows.hashPairs φ xs).length) :
    v.mem 214 = ((TileRows.hashPairs φ xs).length : ℤ) ∧ v.mem 215 = 0 ∧
    overflow v.mem = true ∧ R.Check.readPayload xs.get v.mem = [] ∧
    ∀ i ≤ steps, ∀ y ∈ (run P i t).support, ∀ a, (request p Q φ xs).out-1 ≤ a →
      y.mem a = t.mem a := by
  obtain ⟨flag,exceeded,_,values,empty⟩ := d.result.reject excess
  exact ⟨d.result.count,flag,exceeded,values,d.empty_frame hp empty⟩

/-- Relative peak space is optional and needs the machine's usual initial
peak invariant. It imposes no extra assumptions on the paid return. -/
theorem peak (hw : WellFormed t) :
    v.peak ≤ t.peak + 2 * bitCost xs.length n p Q t.pc (emitted Q φ xs) := by
  have path : v ∈ (run P steps t).support := by
    rw [d.returned.result]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  have := peak_le_initial_plus_twice_elapsed P steps t v hw path
  have := d.time
  omega

end Paid

#print axioms bounds
#print axioms Paid.no_spill
#print axioms Paid.empty_frame
#print axioms Paid.rejection
#print axioms Paid.peak

end CVPRelease.FlexBucket
