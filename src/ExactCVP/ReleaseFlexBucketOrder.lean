import ExactCVP.ReleaseFlexBucketReadback

/-!
# Signed requests and occurrence order

Both sides of the recursive tile join start from the full list of positions.
Equal coefficient rows remain separate throughout. Projection to values is
performed only after identifying the ordered list of pairs of positions.
-/

namespace CVPRelease.FlexBucket

open CVP.Recombination (Draw)
open Spec (Coeff)
open Pilot Pilot.Connecting
open BucketOrder (key parity)

variable {n k : ℕ} (p Q : ℕ) (φ : Draw k n) (xs : List (Coeff n))

/-- The caller tags these Boolean arrays in matrix, offset, record order.
The base and quota are passed as words in the descriptor. -/
def request : Batch xs.length n k :=
  ⟨p, Q, fun i j => decide ((φ.1 i j).val = 1), fun i => decide ((φ.2 i).val = 1),
    fun i => parity (xs.get i)⟩

/-- Stable reference order on the original indices, before gating. -/
def stable : List (Fin xs.length × Fin xs.length) :=
  TileRows.bucketJoin (fun i => TileRows.leftBit φ (xs.get i))
    (fun i => TileRows.rightBit φ (xs.get i))
    (List.finRange k) (List.finRange xs.length) (List.finRange xs.length)

/-- All or none of the reference sequence, including all pairs at equality. -/
def selected : List (Fin xs.length × Fin xs.length) :=
  if (TileRows.hashPairs φ xs).length ≤ Q then stable φ xs else []

def emitted : ℕ :=
  if (TileRows.hashPairs φ xs).length ≤ Q then (TileRows.hashPairs φ xs).length else 0

def payload : List (Coeff n × Coeff n) :=
  if (TileRows.hashPairs φ xs).length ≤ Q then TileRows.hashPairs φ xs else []

theorem f_key (i : Fin xs.length) :
    (request p Q φ xs).f i = key (TileRows.leftBit φ) (List.finRange k) (xs.get i) := by
  simp only [BucketOrder.key_finRange, BucketOrder.left_digit]
  exact (B.HashRAM.digits_hash (boolMatrix φ.1) (parity (xs.get i))).symm

theorem g_key (i : Fin xs.length) :
    (request p Q φ xs).g i = key (TileRows.rightBit φ) (List.finRange k) (xs.get i) := by
  simp only [BucketOrder.key_finRange, BucketOrder.right_digit]
  exact (B.HashRAM.digits_masked (boolVec φ.2) (boolMatrix φ.1) (parity (xs.get i))).symm

theorem trace_eq_stable : (request p Q φ xs).trace = stable φ xs := by
  rw [Batch.trace, funext (f_key p Q φ xs), funext (g_key p Q φ xs),
    stable, ← BucketOrder.scan_eq_bucketJoin, List.length_finRange]
  rfl

theorem trace_map_eq_hashPairs :
    (request p Q φ xs).trace.map (fun ij => (xs.get ij.1, xs.get ij.2)) =
      TileRows.hashPairs φ xs := by
  rw [Batch.trace, funext (f_key p Q φ xs), funext (g_key p Q φ xs)]
  have scan := BucketOrder.map_pairs_eq_bucketJoin (TileRows.leftBit φ) (TileRows.rightBit φ)
    (List.finRange k) xs.get
  rw [List.length_finRange, List.ofFn_get] at scan
  exact scan

theorem stable_map_eq_hashPairs :
    (stable φ xs).map (fun ij => (xs.get ij.1, xs.get ij.2)) = TileRows.hashPairs φ xs := by
  rw [← trace_eq_stable 258 0, trace_map_eq_hashPairs]

theorem K_eq_length : (request p Q φ xs).K = (TileRows.hashPairs φ xs).length := by
  rw [← trace_map_eq_hashPairs p Q, List.length_map, Batch.trace_length]

theorem count_bound : (TileRows.hashPairs φ xs).length ≤ xs.length * xs.length := by
  rw [← K_eq_length 258 0]
  exact Batch.K_le _

theorem emitted_eq : (request p Q φ xs).emitted = emitted Q φ xs := by
  rw [Batch.emitted, K_eq_length]
  rfl

theorem result_eq : (request p Q φ xs).result = selected Q φ xs := by
  rw [Batch.result, K_eq_length, trace_eq_stable]
  rfl

theorem selected_length : (selected Q φ xs).length = emitted Q φ xs := by
  rw [← result_eq 258, Batch.result_length, emitted_eq]

theorem selected_map : (selected Q φ xs).map (fun ij => (xs.get ij.1, xs.get ij.2)) =
    payload Q φ xs := by
  unfold selected payload
  split
  · exact stable_map_eq_hashPairs φ xs
  · rfl

/-- A quota-sized index is never needed. The domain has precisely the emitted length. -/
def pairedIDs : LabelMaterial.Pairs (emitted Q φ xs) xs.length :=
  fun i => (selected Q φ xs).get (Fin.cast (selected_length Q φ xs).symm i)

theorem pairedIDs_list : List.ofFn (pairedIDs Q φ xs) = selected Q φ xs := by
  apply List.ext_getElem
  · rw [List.length_ofFn, selected_length]
  · intro i hi hj
    rw [List.getElem_ofFn]
    rfl

theorem pairedIDs_payload :
    (List.ofFn (pairedIDs Q φ xs)).map (fun ij => (xs.get ij.1, xs.get ij.2)) =
      payload Q φ xs := by
  rw [pairedIDs_list, selected_map]

#print axioms request
#print axioms stable
#print axioms selected
#print axioms f_key
#print axioms g_key
#print axioms trace_eq_stable
#print axioms trace_map_eq_hashPairs
#print axioms K_eq_length
#print axioms result_eq
#print axioms emitted_eq
#print axioms pairedIDs_payload

end CVPRelease.FlexBucket
