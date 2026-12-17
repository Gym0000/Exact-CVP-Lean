import ExactCVP.ReleaseKeyOrder
import ExactCVP.ReleaseStableLast
import ExactCVP.ReleaseSlots
import ExactCVP.ReleaseGroups
import ExactCVP.ReleaseGroupOrderBoundary

/-!
# Stable sorted IDs and chronological descriptors on the word RAM

`CVPRelease.GroupOrder.groupOrder` is a fixed 172-instruction text.
Register 200 holds the key base, 201 the ID base, 202 the number of keys,
204 the pair base, 206 the bit count, 207 the home base and 208 the end
base. Reserve u cells per array except for the pairs, which take 2*u.
Only the seven argument registers and the key table need initial contents.

The program writes natural IDs, performs one stable radix sort and builds
the Slots dictionary. It then scatters sorted offsets to the end table by
home. A forward traversal of original IDs tests the greatest member of
each slice and emits the start and length on the final occurrence.

* `groupOrder_run` and `groupOrder_uniform` give charged Runs interfaces.
  `groupOrder_placed` and `groupOrder_priced` expose the actual execution,
  price and prefix protection at an arbitrary program counter.
  `groupOrder_from_keys` builds its own window using only disjoint
  array ranges above 256. `Regions.adjacent` packs them in 6*u cells.
* `Result.words` gives the pair count in 22 and both contiguous arrays.
  Pair j begins at out + 2*j. Its start is relative to the ID base.
  `Result.slice` and `Result.cover` certify stable slices and unique coverage.
* `groupOrder_keys_run` and `matched_run` identify the precise source
  records of every physical slice. Key creation and subsequent operations
  on projected rows are outside this program.
-/

namespace CVPRelease.GroupOrder

open LinftySVP.Algorithm (Memory)
open LinftySVP.Layered.Main (Window)
open RSA.RAM.Lib (WordsAt)
open RSA.RAM.Lib.Compose (Runs)
open Twice (Pair selectPairs)
open TileRows (key chosen)
open StableLast (lastIDs)
open Slots (home)

variable {n src dst tab stop out b : ℕ} {raw : List (Pair n)}
  {f : Fin raw.length → ℕ} {v : Memory} {w : Window}

/-- Direct access to the chosen-key schedule. Each physical pair indexes
the exact stable sequence of source IDs for its chosen key. -/
structure Handoff (dst tab out : ℕ) (raw : List (Pair n)) (f : Fin raw.length → ℕ)
    (v : Memory) : Prop where
  count : v 22 = ((chosen raw).length : ℤ)
  keys : (lastIDs f).map (fun i => key (raw.get i)) = chosen raw
  schedule : (lastIDs f).map (fun i => (Pilot.B.ids f (f i)).map raw.get) =
    (chosen raw).map (selectPairs raw)
  physical : ∀ j (hj : j < (chosen raw).length), ∃ hj' : j < (lastIDs f).length,
    let i := (lastIDs f)[j]
    let d := (chosen raw)[j]
    key (raw.get i) = d ∧
    v (out+2*j) = (home f i : ℤ) ∧ v (tab+i.val) = (home f i : ℤ) ∧
    v (out+2*j+1) = ((selectPairs raw d).length : ℤ) ∧
    WordsAt v (dst+home f i) (Radix.encode (Pilot.B.ids f (f i))) ∧
    (Pilot.B.ids f (f i)).map raw.get = selectPairs raw d

theorem Result.handoff (h : Result src dst tab stop out b f v)
    (same : ∀ i j, f i = f j ↔ key (raw.get i) = key (raw.get j)) :
    Handoff dst tab out raw f v := by
  have keys := KeyOrder.keys same
  have len : (chosen raw).length = (lastIDs f).length := by rw [← keys,List.length_map]
  refine ⟨by rw [len]; exact h.buffer.count,keys,KeyOrder.schedule same,?_⟩
  intro j hj
  have lt := hj.trans_eq len
  let i := (lastIDs f)[j]
  have atKey : key (raw.get i) = (chosen raw)[j] := by
    have eq := List.getElem_of_eq keys (by simpa using lt)
    rw [List.getElem_map] at eq
    exact eq
  obtain ⟨ptr,size,_⟩ := KeyOrder.physical same h.slots i
  refine ⟨lt,atKey,(h.pair j lt).1,ptr,?_,h.slots.original_slice i,?_⟩
  · rw [← atKey,size]
    exact (h.pair j lt).2
  · rw [← atKey]
    exact KeyOrder.group same i

/-- No source uniqueness or ordering condition on the encoding is used. -/
theorem groupOrder_keys_run
    (same : ∀ i j, f i = f j ↔ key (raw.get i) = key (raw.get j))
    (lay : Layout w src dst tab stop out raw.length b) (bound : ∀ i, f i < 2^b)
    (input : Input v src dst tab stop out b f) :
    Runs w groupOrder v (ticks raw.length b) (writes dst tab stop out raw.length (chosen raw).length)
      (fun z => Result src dst tab stop out b f z ∧ Handoff dst tab out raw f z) := by
  have len : (chosen raw).length = (lastIDs f).length := by
    rw [← KeyOrder.keys same,List.length_map]
  rw [len]
  exact (groupOrder_run lay bound input).result fun _ _ h => ⟨h,h.handoff same⟩

open Spec CVP.FixedMoves CVP.ListCard
open CVP.Recombination (Draw)

variable {m k : ℕ} {B : Basis m n} {s : Fin m → ℚ} {h : Coeff n} {xs : List (Coeff n)}
  {coord : groupOf B ≃+ Coeff n} {φ : Draw k n}

/-- On a matched stream, reading through each actual pair returns the
complete selected fiber, in the raw stream's order. -/
theorem matched_run (ok : TileRows.Matched B s h xs coord φ raw)
    (same : ∀ i j, f i = f j ↔ key (raw.get i) = key (raw.get j))
    (lay : Layout w src dst tab stop out raw.length b) (bound : ∀ i, f i < 2^b)
    (input : Input v src dst tab stop out b f) :
    Runs w groupOrder v (ticks raw.length b) (writes dst tab stop out raw.length (chosen raw).length)
      (fun z => Result src dst tab stop out b f z ∧ Handoff dst tab out raw f z ∧
        ∀ j (hj : j < (chosen raw).length), ∃ (a : ℕ) (ids : List (Fin raw.length)),
          z (out+2*j) = (a : ℤ) ∧ z (out+2*j+1) = (ids.length : ℤ) ∧
          WordsAt z (dst+a) (Radix.encode ids) ∧
          ids.map raw.get = selectPairs raw (chosen raw)[j] ∧
          (∀ p, p ∈ ids.map raw.get ↔ p ∈ Twice.pairs xs (chosen raw)[j]) ∧
          (xs.Nodup → (ids.map raw.get).Perm (Twice.pairs xs (chosen raw)[j]))) := by
  apply (groupOrder_keys_run same lay bound input).result
  rintro z _ ⟨result,hand⟩
  refine ⟨result,hand,?_⟩
  intro j hj
  obtain ⟨lt,_,start,_,len,words,rows⟩ := hand.physical j hj
  refine ⟨_,_,start,?_,words,rows,?_,?_⟩
  · rwa [← rows,List.length_map] at len
  · rw [rows]
    exact ok.mem_fiber (List.getElem_mem hj)
  · rw [rows]
    exact fun nd => ok.fiber_perm nd (List.getElem_mem hj)

-- Executable definitions, text and cost.
#print axioms fillOps
#print axioms scatterOps
#print axioms fetchOps
#print axioms compareOps
#print axioms addressOps
#print axioms storeOps
#print axioms groupOrder
#print axioms groupOrder_clean
#print axioms groupOrder_size
#print axioms kept
#print axioms descriptor
#print axioms descriptors
#print axioms encodePairs
#print axioms ticks
#print axioms timeBound
#print axioms ticks_le

-- Generation, placement and decoding of the two buffers.
#print axioms prepare_run
#print axioms front_run
#print axioms scatter_run
#print axioms collect_run
#print axioms afterSort_run
#print axioms groupOrder_run
#print axioms groupOrder_uniform
#print axioms groupOrder_placed
#print axioms groupOrder_priced
#print axioms groupOrder_from_keys
#print axioms Result.words
#print axioms Result.slice
#print axioms Result.cover
#print axioms groups_perm
#print axioms total_length
#print axioms Result.handoff
#print axioms groupOrder_keys_run
#print axioms matched_run

-- Boundary cases.
#print axioms empty_run
#print axioms zeroBits_run
#print axioms constant_run
#print axioms injective_run
#print axioms Boundary.empty_at_limit
#print axioms Boundary.sample_run

end CVPRelease.GroupOrder
