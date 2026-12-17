import ExactCVP.ReleaseTileRowsBuckets
import ExactCVP.ReadbackCVP
import ExactCVP.HashPack
import ExactCVP.ReleaseBucketOrderKeys

/-!
# Exact bucket order and quota readback for raw coefficient lists

`trace_map_eq_hashPairs` identifies the full position scan with the tile
join. The gate compares its full length with the packed quota, even when
the returned list is empty. Only the execution corollary uses the pilot's
window and loading hypotheses.
-/

namespace CVPRelease.BucketOrder

open Spec (Coeff)
open CVP.Recombination (Draw)
open Pilot
open LinftySVP.Algorithm (Memory)
open RSA.RAM.Lib.Compose (Runs)

variable {n k : ℕ}

section Gate

variable (φ : Draw k n) (xs : List (Coeff n)) (q : List Bool)

/-- Exact order of the full scan, before the quota test. No condition is
imposed on the draw, the input length, or repetitions in the rows. -/
theorem trace_map_eq_hashPairs :
    (input φ xs q).trace.map (fun p => (xs.get p.1, xs.get p.2)) = TileRows.hashPairs φ xs := by
  rw [R.Input.trace, funext (f_eq_key φ xs q), funext (g_eq_key φ xs q)]
  have h := map_pairs_eq_bucketJoin (TileRows.leftBit φ) (TileRows.rightBit φ)
    (List.finRange k) xs.get
  rw [List.length_finRange, List.ofFn_get] at h
  exact h

/-- The histogram product sum is the full occurrence count, even if the
gate will suppress all output. -/
theorem K_eq_length : (input φ xs q).K = (TileRows.hashPairs φ xs).length := by
  rw [← trace_map_eq_hashPairs φ xs q, List.length_map, R.Input.trace_length]

theorem Q_eq_pack : (input φ xs q).Q = B.pack q := rfl

/-- Exact list after the gate, still expressed as a map on source positions. -/
theorem result_map_eq :
    (input φ xs q).result.map (fun p => (xs.get p.1, xs.get p.2)) =
      if (TileRows.hashPairs φ xs).length ≤ B.pack q then TileRows.hashPairs φ xs else [] := by
  rw [R.Input.result, K_eq_length, Q_eq_pack]
  split
  · exact trace_map_eq_hashPairs φ xs q
  · rfl

/-- Only an accepted list contributes to the number of emitted pairs. -/
theorem emitted_eq :
    (input φ xs q).emitted =
      if (TileRows.hashPairs φ xs).length ≤ B.pack q then (TileRows.hashPairs φ xs).length
      else 0 := by
  rw [R.Input.emitted, K_eq_length, Q_eq_pack]

end Gate

section Readback

variable {φ : Draw k n} {xs : List (Coeff n)} {q : List Bool} {s : Memory}
  (h : (input φ xs q).Answer s)

include h

/-- The physical count and flag words record the full length and inclusive
test regardless of the previous contents of the output buffer. -/
theorem answer_gate :
    s 214 = ((TileRows.hashPairs φ xs).length : ℤ) ∧
      s 215 = (if (TileRows.hashPairs φ xs).length ≤ B.pack q then 1 else 0) := by
  rw [← K_eq_length φ xs q, ← Q_eq_pack φ xs q]
  exact ⟨h.2.1, h.2.2.1⟩

/-- The public word decoder exposes the exact count also on rejection. -/
theorem readWords_gate :
    (R.Check.readWords s).1 = decide ((TileRows.hashPairs φ xs).length ≤ B.pack q) ∧
      (R.Check.readWords s).2.1 = (TileRows.hashPairs φ xs).length := by
  rw [R.Check.readWords_eq h, K_eq_length, Q_eq_pack]
  exact ⟨rfl, rfl⟩

/-- Read the original coefficients in the exact order of the emitted words. -/
theorem readPayload_eq :
    R.Check.readPayload xs.get s =
      if (TileRows.hashPairs φ xs).length ≤ B.pack q then TileRows.hashPairs φ xs else [] := by
  rw [R.Check.readPayload_eq h]
  exact result_map_eq φ xs q

theorem readPayload_length :
    (R.Check.readPayload xs.get s).length =
      if (TileRows.hashPairs φ xs).length ≤ B.pack q then (TileRows.hashPairs φ xs).length
      else 0 := by
  rw [R.Check.readPayload_length h, emitted_eq]

theorem readPayload_accept (ok : (TileRows.hashPairs φ xs).length ≤ B.pack q) :
    R.Check.readPayload xs.get s = TileRows.hashPairs φ xs := by
  rw [readPayload_eq h, ite_eq_left ok]

theorem readPayload_reject (tooLarge : B.pack q < (TileRows.hashPairs φ xs).length) :
    R.Check.readPayload xs.get s = [] := by
  rw [readPayload_eq h, ite_eq_right (Nat.not_le.mpr tooLarge)]

end Readback

/-- Strengthen the postcondition of the fixed resident text, preserving its
step bound, arbitrary placement, write prefix and final frame. Only the
pilot's descriptor and tagged inputs must already be loaded. -/
theorem resident {φ : Draw k n} {xs : List (Coeff n)} {q : List Bool} {m : Memory}
    (good : R.Good xs.length k) (loaded : (input φ xs q).Loaded m) :
    Runs (input φ xs q).win R.workText m
      (R.coreSteps xs.length n k
        (if (TileRows.hashPairs φ xs).length ≤ B.pack q then (TileRows.hashPairs φ xs).length
         else 0))
      (input φ xs q).Writes fun s =>
        (input φ xs q).Answer s ∧
        (R.Check.readWords s).1 = decide ((TileRows.hashPairs φ xs).length ≤ B.pack q) ∧
        (R.Check.readWords s).2.1 = (TileRows.hashPairs φ xs).length ∧
        R.Check.readPayload xs.get s =
          if (TileRows.hashPairs φ xs).length ≤ B.pack q then TileRows.hashPairs φ xs else [] := by
  rw [← emitted_eq φ xs q]
  apply ((input φ xs q).resident good loaded).result
  intro s _ h
  exact ⟨h, (readWords_gate h).1, (readWords_gate h).2, readPayload_eq h⟩

section Boundary

/-- At width zero there is one bucket. Diagonal and repeated occurrences
all participate in its left-major Cartesian product. -/
theorem trace_map_zero (φ : Draw 0 n) (xs : List (Coeff n)) (q : List Bool) :
    (input φ xs q).trace.map (fun p => (xs.get p.1, xs.get p.2)) = xs ×ˢ xs := by
  rw [trace_map_eq_hashPairs]
  rfl

theorem readPayload_zero {φ : Draw 0 n} {xs : List (Coeff n)} {q : List Bool} {s : Memory}
    (h : (input φ xs q).Answer s) :
    R.Check.readPayload xs.get s =
      if xs.length * xs.length ≤ B.pack q then xs ×ˢ xs else [] := by
  rw [readPayload_eq h, ← trace_map_eq_hashPairs φ xs q, trace_map_zero, List.length_product]

theorem hashPairs_nil (φ : Draw k n) : TileRows.hashPairs φ [] = [] := by
  rw [TileRows.hashPairs, TileRows.hashPairsWith, ← scan_eq_bucketJoin]
  simp [bucket, List.product]

theorem trace_nil (φ : Draw k n) (q : List Bool) : (input φ [] q).trace = [] := by
  simpa [hashPairs_nil] using trace_map_eq_hashPairs φ [] q

/-- The empty request passes even at quota zero, for every hash width. -/
theorem readback_nil {φ : Draw k n} {q : List Bool} {s : Memory}
    (h : (input φ [] q).Answer s) :
    (R.Check.readWords s).1 = true ∧ (R.Check.readWords s).2.1 = 0 ∧
      R.Check.readPayload ([] : List (Coeff n)).get s = [] := by
  have gate := readWords_gate h
  simp only [hashPairs_nil, List.length_nil, Nat.zero_le, decide_true] at gate
  refine ⟨gate.1, gate.2, ?_⟩
  rw [readPayload_eq h, hashPairs_nil, ite_self]

/- The left IDs are 3, 1, 3, 1, 0, 2. Flipping the high bit gives
   1, 3, 1, 3, 2, 0. This distinguishes the two bit orders and checks
   the inner and outer product order on repeated and colliding rows.
   The ten pairs fit quota 10 exactly and exceed quota 9 by one. -/
private theorem two_bit_order :
    let φ : Draw 2 2 := (!![1, 0; 0, 1], ![1, 0])
    let xs : List (Coeff 2) := [![1, 1], ![0, -1], ![1, 1], ![-2, 3], ![0, 0], ![1, 0]]
    let expected : List (Fin xs.length × Fin xs.length) :=
      [(4, 5), (1, 0), (1, 2), (3, 0), (3, 2),
       (5, 4), (0, 1), (0, 3), (2, 1), (2, 3)]
    (input φ xs []).trace = expected ∧
      (input φ xs [true, false, true, false]).result = expected ∧
      (input φ xs [true, false, false, true]).result = [] := by
  decide

end Boundary

#print axioms TileRows.hashPairs
#print axioms R.Input.trace
#print axioms R.Check.readPayload
#print axioms trace_map_eq_hashPairs
#print axioms K_eq_length
#print axioms Q_eq_pack
#print axioms result_map_eq
#print axioms emitted_eq
#print axioms answer_gate
#print axioms readWords_gate
#print axioms readPayload_eq
#print axioms readPayload_length
#print axioms readPayload_accept
#print axioms readPayload_reject
#print axioms R.workText
#print axioms resident
#print axioms trace_map_zero
#print axioms readPayload_zero
#print axioms hashPairs_nil
#print axioms trace_nil
#print axioms readback_nil
#print axioms two_bit_order

end CVPRelease.BucketOrder
