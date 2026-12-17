import ExactCVP.ReleaseGroupSliceSpace

/-!
# A canonical raw stream and a filtered list of source payloads

The input pair table determines the reference stream without choosing an
inverse for any coefficient value. These computations specify the result.
The text never constructs a filter, compares rows or searches for a key.
-/

namespace CVPRelease.GroupSlice

open LinftySVP.Algorithm (Memory)
open LinftySVP.Layered.Main (Window)
open RSA.RAM.Lib (WordsAt)
open Split (IntTable)
open Spec (Coeff)
open Twice (Pair selectPairs)
open TileRows (key chosen)
open LabelMaterial (Pairs)
open DistinctRows (Materialized)

variable {W : Window} {s v : Memory} {u r m n j : ℕ} {A : IntTable u n}
  {C : Twice.Cleared m n} {h d : Coeff n} {B : Bases} {raw : List (Pair n)}
  {ids : Pairs raw.length u} {p : Pairs r u}

/-- The raw list is determined by the two source words at every occurrence. -/
def records (A : IntTable u n) (p : Pairs r u) := List.ofFn (decode A ∘ p)

/-- Stable filtering on the original ID pairs, before either distinct pass. -/
def selectedIDs (A : IntTable u n) (p : Pairs r u) (d : Coeff n) :=
  (List.ofFn p).filter fun ab =>
    (List.finRange n).all fun j => decide (key (decode A ab) j = d j)

def encodeIDs (ps : List (Fin u × Fin u)) : List ℤ :=
  ps.flatMap fun ab => [(ab.1.val : ℤ), (ab.2.val : ℤ)]

theorem records_length (A : IntTable u n) (p : Pairs r u) :
    (records A p).length = r := List.length_ofFn

theorem represents_iff : Represents raw A ids ↔ records A ids = raw := by
  constructor
  · intro h
    rw [records, show decode A ∘ ids = raw.get from (funext h).symm, List.ofFn_get]
  · intro eq i
    have same := List.getElem_of_eq eq (show i.val < (records A ids).length by
      rw [records_length]; exact i.isLt)
    simp only [records, List.getElem_ofFn, Function.comp_apply] at same
    exact same.symm

theorem selected_eq (rep : Represents raw A ids) (d : Coeff n) :
    selectedIDs A ids d = (positions raw d).map ids := by
  unfold Represents at rep
  let test := fun ab : Fin u × Fin u =>
    (List.finRange n).all fun j => decide (key (decode A ab) j = d j)
  have eq : positions raw d = (List.finRange raw.length).filter (test ∘ ids) := by
    simp only [positions, test, Function.comp_def, rep]
  rw [eq, ← List.filter_map, ← List.ofFn_eq_map]
  rfl

theorem payload_words {base : ℕ} {ps : List (Fin u × Fin u)}
    (data : LabelMaterial.IdsAt v base ps.get) : WordsAt v base (encodeIDs ps) := by
  let ds := ps.map fun ab => (ab.1.val, ab.2.val)
  have eq : encodeIDs ps = GroupOrder.encodePairs ds := by
    simp [ds, encodeIDs, GroupOrder.encodePairs, List.flatMap_map]
  rw [eq]
  apply GroupOrder.pairs_words
  intro i hi
  have lt : i < ps.length := by simpa [ds] using hi
  dsimp only [ds]
  rw [List.getElem_map, Nat.mul_comm 2]
  exact data ⟨i,lt⟩

/-- The two separate table views and the actual ID payload stream. Both
views are indexed by the count read back from the returning memory. -/
structure Output (B : Bases) (j : ℕ) (raw : List (Pair n)) (d : Coeff n)
    (C : Twice.Cleared m n) (A : IntTable u n) (h : Coeff n) (p : Pairs r u)
    (s v : Memory) : Prop where
  saved : Preserved B r (chosen raw).length m (selectPairs raw d).length s v
  args : Args B r m j v
  start : v 216 = s (B.desc+2*j)
  lengthWord : v 22 = s (B.desc+2*j+1)
  positive : 0 < (selectPairs raw d).length
  count : v 22 = ((selectPairs raw d).length : ℤ)
  mid : Materialized v B.outW ((selectPairs raw d).map (C.midRow h))
  delta : Materialized v B.outZ ((selectPairs raw d).map C.diffRow)
  payload : LabelMaterial.IdsAt v B.outIDs (selectedIDs A p d).get
  words : WordsAt v B.outIDs (encodeIDs (selectedIDs A p d))
  decodeIDs : (selectedIDs A p d).map (decode A) = selectPairs raw d

theorem Delivered.output (done : Delivered B raw j d C A h ids s v)
    (rep : Represents raw A ids) : Output B j raw d C A h ids s v := by
  have saved := done.physical.saved
  have sl := done.physical.slice
  have start := done.physical.start.trans sl.start.symm
  have size := done.physical.count.trans sl.count.symm
  have ri : LabelMaterial.IdsAt v B.outIDs (selectedIDs A ids d).get := by
    rw [selected_eq rep]
    intro i
    have hi : i.val < (positions raw d).length := by simpa using i.isLt
    simpa [List.get_eq_getElem] using done.idsAt ⟨i.val, hi⟩
  have addr (t : ℕ) (ht : t < 2*(chosen raw).length) : v (B.desc+t) = s (B.desc+t) :=
    saved.inputs _ (Finset.mem_union_right _ (RSA.RAM.Lib.Compose.mem_rg.mpr (by omega)))
  have hj := sl.index
  rw [positions_length] at saved
  refine ⟨saved, done.physical.args, start.trans (addr _ (by omega)), ?_,
    done.positive, done.count, done.mid, done.delta, ri, payload_words ri, ?_⟩
  · rw [Nat.add_assoc] at size ⊢
    exact size.trans (addr _ (by omega))
  · rw [selected_eq rep]
    exact done.decodeIDs

theorem Output.views (done : Output B j raw d C A h p s v) :
    List.ofFn (Edge.tableView v B.outW (v 22).toNat m) = (selectPairs raw d).map (C.midRow h) ∧
    List.ofFn (Edge.tableView v B.outZ (v 22).toNat m) = (selectPairs raw d).map C.diffRow ∧
    ∃ valid : LabelMaterial.InRange v B.outIDs (v 22).toNat u,
      List.ofFn (LabelMaterial.readIds v B.outIDs (v 22).toNat u valid) = selectedIDs A p d := by
  refine ⟨done.mid.view, done.delta.view, ?_⟩
  have len : (v 22).toNat = (selectedIDs A p d).length := by
    rw [done.count, Int.toNat_natCast, ← done.decodeIDs, List.length_map]
  rw [len]
  have valid : LabelMaterial.InRange v B.outIDs (selectedIDs A p d).length u := by
    intro i
    rw [(done.payload i).1, (done.payload i).2]
    exact ⟨⟨by omega, by exact_mod_cast ((selectedIDs A p d).get i).1.isLt⟩,
      ⟨by omega, by exact_mod_cast ((selectedIDs A p d).get i).2.isLt⟩⟩
  have read : LabelMaterial.readIds v B.outIDs (selectedIDs A p d).length u valid =
      (selectedIDs A p d).get := by
    funext i
    apply Prod.ext <;> apply Fin.ext <;>
      simp only [LabelMaterial.readIds, (done.payload i).1, (done.payload i).2, Int.toNat_natCast]
  exact ⟨valid, by rw [read, List.ofFn_get]⟩

/-- The independently usable row-width hypotheses for the two subsequent
DistinctRows calls, at the physical count and without a positive m assumption. -/
theorem Output.fits {w : ℕ} (done : Output B j raw d C A h p s v)
    (bd : LabelMaterial.Bounds w C A h) :
    Edge.FitsTable (MatVec.sumWidth (w+2) n + 1) (Edge.tableView v B.outW (v 22).toNat m) ∧
    Edge.FitsTable (MatVec.sumWidth (w+2) n) (Edge.tableView v B.outZ (v 22).toNat m) := by
  have transfer {q : ℕ} {T : IntTable (v 22).toNat m} {F : Pair n → Fin m → ℤ}
      (view : List.ofFn T = (selectPairs raw d).map F)
      (fit : ∀ ab : Fin u × Fin u, Edge.Fits q (F (decode A ab))) : Edge.FitsTable q T := by
    intro i
    have mem : T i ∈ List.ofFn T := List.mem_ofFn.mpr ⟨i, rfl⟩
    rw [view, ← done.decodeIDs, List.map_map] at mem
    obtain ⟨ab, _, eq⟩ := List.mem_map.mp mem
    rw [← eq]
    exact fit ab
  exact ⟨transfer done.mid.view (fun ab =>
      (LabelMaterial.result_bits bd (fun _ : Fin 1 => ab)).1 0),
    transfer done.delta.view (fun ab =>
      (LabelMaterial.result_bits bd (fun _ : Fin 1 => ab)).2 0)⟩

#print axioms records
#print axioms selectedIDs
#print axioms encodeIDs
#print axioms represents_iff
#print axioms selected_eq
#print axioms Delivered.output
#print axioms Output.views
#print axioms Output.fits

end CVPRelease.GroupSlice
