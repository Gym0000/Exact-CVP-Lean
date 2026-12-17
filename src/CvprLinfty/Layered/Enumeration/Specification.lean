module

public import CvprLinfty.Layered.Enumeration.Proofs.Cardinality
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section


/-! # Public list output for enumeration of all infinity-shortest vectors -/

namespace CvprLinfty.Layered.Enumeration

open Algorithm
open CvprFasterSVP.GDD26 (encNat encVec decNat decRats decNat_encNat decRats_encVec)

variable {n : ℕ}

/-- Dimension, number of vectors, then their coordinates in list order. -/
def encodeVectorList (vs : List (Vec n)) : List Bool :=
  encNat n ++ encNat vs.length ++ (vs.map encVec).flatten

def readVectors (n : ℕ) : ℕ → List Bool → Option (List (Vec n))
  | 0, bs => if bs.isEmpty then some [] else none
  | count + 1, bs => do
    let (qs, rest) ← decRats n bs
    if h : qs.length = n then
      let tail ← readVectors n count rest
      return (fun i : Fin n => qs[i.val]) :: tail
    else none

theorem readVectors_payload (vs : List (Vec n)) :
    readVectors n vs.length (vs.map encVec).flatten = some vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp [readVectors, decRats_encVec, ih]

def parseVectorList (n : ℕ) (bs : List Bool) : Option (List (Vec n)) := do
  let (dim, rest) ← decNat bs
  if dim = n then
    let (count, body) ← decNat rest
    readVectors n count body
  else none

/-- The last vector must consume the whole payload. Comparing the parsed list's
canonical encoding also checks the headers and the rational representations. -/
def decodeVectorList (n : ℕ) (bs : List Bool) : Option (List (Vec n)) :=
  (parseVectorList n bs).filter fun vs => encodeVectorList vs == bs

@[simp] theorem decodeVectorList_encodeVectorList (vs : List (Vec n)) :
    decodeVectorList n (encodeVectorList vs) = some vs := by
  simp [decodeVectorList, parseVectorList, encodeVectorList, List.append_assoc,
    decNat_encNat, readVectors_payload]

noncomputable section


end
end CvprLinfty.Layered.Enumeration
