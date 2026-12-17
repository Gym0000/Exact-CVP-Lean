import ExactCVP.ReleaseGroupBuildMemory

/-! # Pointwise lookup at the published addresses -/

namespace CVPRelease.GroupBuild

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (TableAt RowAt Fits FitsTable ExactRun)
open Split (IntTable)
open LabelMaterial (Pairs)
open GroupSlice (packed records)
open TileRows (chosen)

open Spec (Coeff)
open GroupSlice (positions selectedIDs decode)
open Twice (selectPairs)

variable {x : Sources} {u r v m n w : ℕ} {s z : Memory}
  {C : Twice.Cleared m n} {A : IntTable u n} {Y : IntTable v n}
  {h : Fin n → ℤ} {p : Pairs r u}

variable {l : Plan} {j a : ℕ} {ids : List (Fin r)} {key : Coeff n}

/-- One chronological descriptor with its relative offset, strictly
increasing occurrence IDs, and exact two-word source pairs. -/
structure Descriptor (l : Plan) (A : IntTable u n) (p : Pairs r u)
    (j a : ℕ) (ids : List (Fin r)) (key : Coeff n) (s : Memory) : Prop where
  start : s (l.desc + 2*j) = (a : ℤ)
  count : s (l.desc + 2*j + 1) = (ids.length : ℤ)
  positive : 0 < ids.length
  bound : a + ids.length ≤ r
  strict : ids.Pairwise (· < ·)
  words : WordsAt s (l.sorted + a) (Radix.encode ids)
  payload : ids.map p = selectedIDs A p key
  decoded : (ids.map p).map (decode A) = selectPairs (GroupSlice.records A p) key

theorem Built.descriptor (d : Built l C A Y h p s) (j : ℕ)
    (hj : j < (chosen (records A p)).length) :
    ∃ a ids, Descriptor l A p j a ids (chosen (records A p))[j] s := by
  have len := GroupSlice.records_length A p
  generalize eq : records A p = raw at len hj ⊢
  subst r
  have rep := GroupSlice.represents_iff.mpr eq
  have hand := GroupSlice.common_handoff d.material d.order rep
  obtain ⟨lt, _, start, _, count, stream, rows⟩ := hand.physical j hj
  let f := packed A p
  let i := (StableLast.lastIDs f)[j]
  let is := Pilot.B.ids f (f i)
  have strict : is.Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
  have idEq : is = positions raw (chosen raw)[j] := GroupSlice.positions_unique strict rows
  refine ⟨Slots.home f i, is, start, ?_, Slots.multiplicity_pos f i, Slots.home_bound f i,
    strict, stream, ?_, ?_⟩
  · rw [idEq, GroupSlice.positions_length]
    exact count
  · rw [idEq, GroupSlice.selected_eq rep]
  · rw [eq, List.map_map, show decode A ∘ p = raw.get from (funext rep).symm]
    exact rows

/-- One physical read from the sorted stream determines both original
IDs, both signed image rows and the parity label. -/
theorem Descriptor.at_rank (sl : Descriptor l A p j a ids key s)
    (d : Built l C A Y h p s) (i : Fin ids.length) :
    let t := ids.get i
    let pair := p t
    s (l.sorted+a+i.val) = (t.val : ℤ) ∧
    s (l.left.ids+t.val*2) = (pair.1.val : ℤ) ∧
    s (l.left.ids+t.val*2+1) = (pair.2.val : ℤ) ∧
    Twice.label (A pair.1) (A pair.2) = key ∧
    (∀ e : Fin m, s (l.left.mid+t.val*m+e.val) = C.W' h (A pair.1) (A pair.2) e ∧
      s (l.left.delta+t.val*m+e.val) = C.Z' (A pair.1) (A pair.2) e) := by
  have mem : decode A (p (ids.get i)) ∈ selectPairs (records A p) key := by
    rw [← sl.decoded]
    exact List.mem_map_of_mem (List.mem_map_of_mem (List.get_mem ..))
  have old := d.material.at_index (ids.get i)
  exact ⟨Radix.ids_iff.mpr sl.words i.val i.isLt, old.1, old.2.1,
    (Twice.mem_selectPairs.mp mem).2, old.2.2.2.2⟩

/-- Every sorted position belongs to exactly one of the descriptors
counted by register 22. -/
theorem Built.cover (d : Built l C A Y h p s) (k : ℕ) (hk : k < r) :
    ∃! i : Fin (s 22).toNat, s (l.desc+2*i.val) ≤ (k : ℤ) ∧
      (k : ℤ) < s (l.desc+2*i.val) + s (l.desc+2*i.val+1) := by
  rw [d.order.words.1, Int.toNat_natCast]
  exact d.order.cover hk

/-- Sum the actual length words, counting repeated occurrences. -/
theorem Built.total (d : Built l C A Y h p s) :
    ((List.range (s 22).toNat).map (fun j => (s (l.desc+2*j+1)).toNat)).sum = r := by
  let f := packed A p
  have same :
      (List.range (s 22).toNat).map (fun j => (s (l.desc+2*j+1)).toNat) =
      (GroupOrder.descriptors f).map Prod.snd := by
    rw [d.order.words.1, Int.toNat_natCast]
    apply List.ext_getElem
    · simp [GroupOrder.descriptors, f]
    intro i hi hi'
    have lt : i < (StableLast.lastIDs f).length := by simpa [f] using hi
    simp only [List.getElem_map, List.getElem_range, GroupOrder.descriptors, GroupOrder.descriptor]
    rw [(d.order.pair i lt).2, Int.toNat_natCast]
  rw [same, GroupOrder.total_length]

open CVP.FixedMoves CVP.ListCard
open CVP.Recombination (Draw)

/-- If the supplied stream has the semantic matching property, its
physical slice enumerates the complete fiber. This implication adds no
matching requirement to the machine execution. -/
theorem Built.matched {B : Spec.Basis m n} {t : Fin m → ℚ} {k : ℕ}
    {coord : groupOf B ≃+ Coeff n} {φ : Draw k n}
    (d : Built l C A Y h p s)
    (matchOK : TileRows.Matched B t h (List.ofFn A) coord φ (records A p))
    (j : ℕ) (hj : j < (chosen (records A p)).length) :
    let key := (chosen (records A p))[j]
    ∃ a ids, Descriptor l A p j a ids key s ∧
      (∀ q, q ∈ (ids.map p).map (decode A) ↔ q ∈ Twice.pairs (List.ofFn A) key) ∧
      ((List.ofFn A).Nodup → ((ids.map p).map (decode A)).Perm (Twice.pairs (List.ofFn A) key)) := by
  obtain ⟨a, ids, sl⟩ := d.descriptor j hj
  refine ⟨a, ids, sl, ?_⟩
  rw [sl.decoded]
  exact ⟨matchOK.mem_fiber (List.getElem_mem hj), fun nd => matchOK.fiber_perm nd (List.getElem_mem hj)⟩

#print axioms Built.descriptor
#print axioms Descriptor.at_rank
#print axioms Built.cover
#print axioms Built.total
#print axioms Built.matched

end CVPRelease.GroupBuild
