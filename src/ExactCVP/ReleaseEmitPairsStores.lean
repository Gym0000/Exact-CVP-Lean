import ExactCVP.ReleaseEmitPairsPlaced

/-!
# Exact coverage of the destinations

Count physical stores, even when the overwritten word already equals
the quotient. Each hit writes the route and then the signed row in order.
-/

namespace CVPRelease.EmitPairs

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVP.IntegerAveraging Chronology
open Edge (Log Observed ExactRun loopLog)
open Chunks (Access blockLog indirect)

variable {W : Window} {p : Bases} {u n h D : ℕ}
    {X : Fin u → Vec n} {R : Fin u → ℕ} {hs : List (Hit u)}

def storeCells : Access → List ℕ
  | .read _ _ => []
  | .write q _ => [q]

def stores (l : Log) := (l.filterMap id).flatMap storeCells

def slots (p : Bases) (n i : ℕ) : List ℕ :=
  (p.outR+i) :: (List.finRange n).map (fun j => p.outX+i*n+j.val)

theorem hit_stores (p : Bases) (X : Fin u → Vec n) (R : Fin u → ℕ)
    (D i : ℕ) (t : Hit u) : (hitIO p X R D i t).flatMap storeCells = slots p n i := by
  rw [hitIO, List.flatMap_append, List.flatMap_assoc]
  have cells (js : List (Fin n)) :
      js.flatMap (fun j => (coordinateIO (p.x+t.2.1.val*n) (p.x+t.2.2.val*n)
        (p.outX+i*n) (X t.2.1) (X t.2.2) j).flatMap storeCells) =
        js.map (fun j => p.outX+i*n+j.val) := by
    induction js with
    | nil => rfl
    | cons j js ih => rw [List.flatMap_cons, ih]; rfl
  rw [cells]
  rfl

theorem store_order (p : Bases) (X : Fin u → Vec n) (R : Fin u → ℕ)
    (hs : List (Hit u)) (D : ℕ) :
    stores (schedule p X R hs D) =
      (List.finRange hs.length).flatMap fun i => slots p n i.val := by
  simp only [stores, schedule_order, List.flatMap_assoc, hit_stores]

theorem store_count (p : Bases) (X : Fin u → Vec n) (R : Fin u → ℕ)
    (hs : List (Hit u)) (D : ℕ) :
    (stores (schedule p X R hs D)).length = hs.length*n+hs.length := by
  have len (is : List (Fin hs.length)) :
      (is.flatMap fun i => slots p n i.val).length = is.length*n+is.length := by
    induction is with
    | nil => simp
    | cons i is ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.succ_mul]
      simp only [slots, List.length_cons, List.length_map, List.length_finRange]
      omega
  rw [store_order, len, List.length_finRange]

theorem store_coverage (p : Bases) (X : Fin u → Vec n) (R : Fin u → ℕ)
    (hs : List (Hit u)) (D : ℕ) :
    (stores (schedule p X R hs D)).toFinset = outputs p n hs.length := by
  rw [store_order]
  ext q
  rw [List.mem_toFinset, List.mem_flatMap, outputs, Finset.mem_union]
  constructor
  · rintro ⟨i, _, mem⟩
    rw [slots, List.mem_cons] at mem
    rcases mem with rfl | mem
    · exact Or.inr (out_route p i)
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp mem
      exact Or.inl (Edge.row_mem p.outX i j)
  · rintro (x | r)
    · obtain ⟨lo, hi⟩ := mem_rg.mp x
      let k : Fin (hs.length*n) := ⟨q-p.outX, by omega⟩
      refine ⟨k.divNat, List.mem_finRange _, List.mem_cons.mpr (Or.inr
        (List.mem_map.mpr ⟨k.modNat, List.mem_finRange _, ?_⟩))⟩
      rw [Nat.add_assoc, Edge.flat_index]
      exact Nat.add_sub_of_le lo
    · obtain ⟨lo, hi⟩ := mem_rg.mp r
      exact ⟨⟨q-p.outR, by omega⟩, List.mem_finRange _,
        List.mem_cons.mpr (Or.inl (Nat.add_sub_of_le lo).symm)⟩

theorem stores_once (lay : Layout W p u n hs.length) (X : Fin u → Vec n) (R : Fin u → ℕ)
    (D : ℕ) : (stores (schedule p X R hs D)).Nodup := by
  let l := stores (schedule p X R hs D)
  have size : l.toFinset.card = l.length := by
    rw [show l = stores (schedule p X R hs D) from rfl, store_coverage, output_size lay, store_count]
  exact (Multiset.toFinset_card_eq_card_iff_nodup (m := (l : Multiset ℕ))).mp size

theorem store_exactly_once (lay : Layout W p u n hs.length) (X : Fin u → Vec n) (R : Fin u → ℕ)
    (D : ℕ) {q : ℕ} (mem : q ∈ outputs p n hs.length) :
    (stores (schedule p X R hs D)).count q = 1 := by
  rw [← store_coverage p X R hs D, List.mem_toFinset] at mem
  exact List.count_eq_one_of_mem (stores_once lay X R D) mem

#print axioms store_exactly_once

end CVPRelease.EmitPairs
