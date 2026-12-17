import ExactCVP.ReleaseGroupSliceOrder

/-! # Materialized signed rows and ordered two-word provenance -/

namespace CVPRelease.GroupSlice

open LinftySVP.Algorithm (Memory bits)
open LinftySVP.Layered.Main (Window)
open RSA.RAM.Lib (WordsAt)
open Split (IntTable)
open Spec (Coeff)
open Twice (Pair selectPairs)
open LabelMaterial (Pairs idTable mids deltas)
open DistinctRows (Materialized)
open TileRows (chosen key)

variable {u r m n w j sorted desc tab stop bitsN : ℕ} {s v : Memory}
  {raw : List (Pair n)} {f : Fin raw.length → ℕ} {d : Coeff n}
  {b : LabelMaterial.Bases} {B : Bases} {A : IntTable u n} {h : Coeff n}
  {ids : Pairs raw.length u} {C : Twice.Cleared m n}

structure Destinations where
  mid : ℕ
  delta : ℕ
  pairs : ℕ

/-- Reuse the five published pointers without moving any table. -/
def connect (b : LabelMaterial.Bases) (sorted desc : ℕ) (o : Destinations) : Bases :=
  ⟨b.mid, b.delta, b.ids, sorted, desc, o.mid, o.delta, o.pairs⟩

/-- Four additional words beyond the two returning interfaces. -/
structure Request (o : Destinations) (j : ℕ) (s : Memory) : Prop where
  index : s 209 = (j : ℤ)
  mid : s 231 = (o.mid : ℤ)
  delta : s 232 = (o.delta : ℤ)
  pairs : s 233 = (o.pairs : ℤ)

variable {o : Destinations}

/-- Meaning of the ordered source payloads. This is pointwise in occurrence
position, and imposes no uniqueness on coefficients or source IDs. -/
def decode (A : IntTable u n) (p : Fin u × Fin u) : Pair n := (A p.1, A p.2)

def Represents (raw : List (Pair n)) (A : IntTable u n) (ids : Pairs raw.length u) : Prop :=
  ∀ i, raw.get i = decode A (ids i)

theorem material_args {p : Pairs r u} (mat : LabelMaterial.Result b C A h p s)
    (ptr : s 201 = (sorted : ℤ)) (base : s 204 = (desc : ℤ)) (req : Request o j s) :
    Args (connect b sorted desc o) r m j s :=
  ⟨ptr, base, req.index, mat.original.num, mat.material.input.args.count,
    mat.material.input.args.pairs, mat.original.mid, mat.original.delta, req.mid, req.delta,
    req.pairs⟩

theorem material_tables {p : Pairs r u} (mat : LabelMaterial.Result b C A h p s) (sorted desc : ℕ)
    (o : Destinations) :
    Tables (connect b sorted desc o) (mids C A h p) (deltas C A p) (idTable p) s :=
  ⟨mat.mid, mat.delta,
    Edge.tableAt_iff_words.mpr (LabelMaterial.ids_iff_words.mp mat.material.input.pairs)⟩

def magnitudeBits (x : ℕ) := if x = 0 then 0 else x.log2+1

theorem magnitudeBits_eq (x : ℕ) : magnitudeBits x = x.size := by
  by_cases h : x = 0
  · simp [magnitudeBits, h]
  rw [magnitudeBits, ite_eq_right h]
  exact le_antisymm (Nat.lt_size.mpr (Nat.log2_self_le h)) (Nat.size_le.mpr Nat.lt_log2_self)

/-- Sufficient payload width derived from the input bounds of LabelMaterial. -/
def width (u n w : ℕ) := max (magnitudeBits u) (2*(w+2) + magnitudeBits n + 1)

theorem width_eq (u n w : ℕ) :
    width u n w = max u.size (MatVec.sumWidth (w+2) n + 1) := by
  rw [width, magnitudeBits_eq, magnitudeBits_eq, MatVec.sumWidth]

theorem material_fits {p : Pairs r u} {q : ℕ} (bd : LabelMaterial.Bounds w C A h)
    (wide : width u n w ≤ q) : Fits q (mids C A h p) (deltas C A p) (idTable p) := by
  obtain ⟨hw, hz⟩ := LabelMaterial.result_bits bd p
  rw [width_eq] at wide
  have hu := (le_max_left _ _).trans wide
  have hm := (le_max_right _ _).trans wide
  refine ⟨fun i e => (hw i e).trans hm, fun i e => (hz i e).trans (by omega), ?_⟩
  intro i e
  have fit (x : Fin u) : bits (x.val : ℤ) ≤ q := (Nat.size_le_size x.isLt.le).trans hu
  unfold idTable
  split <;> exact fit _

/-- The actual key words in the common return state prove the equivalence
needed by GroupOrder. There is no additional agreement assumption on f. -/
theorem common_handoff (mat : LabelMaterial.Result b C A h ids s)
    (order : GroupOrder.Result b.label sorted tab stop desc bitsN f s)
    (rep : Represents raw A ids) : GroupOrder.Handoff sorted tab desc raw f s := by
  apply order.handoff
  intro i l
  have eq := mat.equal_keys i l
  rw [order.slots.sorted.saved.keys i, order.slots.sorted.saved.keys l, Int.natCast_inj] at eq
  rw [rep i, rep l]
  exact eq

/-- Exact pre-deduplication views. The length in 22 also counts rows of
dimension zero. The ID table is interpreted both as words and as pairs of
source positions, in the unmodified order of the selected occurrences. -/
structure Recovered (B : Bases) (raw : List (Pair n)) (d : Coeff n) (C : Twice.Cleared m n)
    (A : IntTable u n) (h : Coeff n) (ids : Pairs raw.length u) (v : Memory) : Prop where
  positive : 0 < (selectPairs raw d).length
  count : v 22 = ((selectPairs raw d).length : ℤ)
  mid : Materialized v B.outW ((selectPairs raw d).map (C.midRow h))
  delta : Materialized v B.outZ ((selectPairs raw d).map C.diffRow)
  pairs : Materialized v B.outIDs ((positions raw d).map (idTable ids))
  idsAt : LabelMaterial.IdsAt v B.outIDs (ids ∘ (positions raw d).get)
  decodeIDs : ((positions raw d).map ids).map (decode A) = selectPairs raw d

theorem recover (post : Copied B (mids C A h ids) (deltas C A ids) (idTable ids)
      (positions raw d) v)
    (pos : 0 < (positions raw d).length) (rep : Represents raw A ids) :
    Recovered B raw d C A h ids v := by
  have order := positions_map raw d
  have len := positions_length raw d
  have w : mids C A h ids = C.midRow h ∘ raw.get := by
    funext i
    rw [Function.comp_apply, rep]
    rfl
  have z : deltas C A ids = C.diffRow ∘ raw.get := by
    funext i
    rw [Function.comp_apply, rep]
    rfl
  refine ⟨pos.trans_eq len, by rw [post.count, len], ?_, ?_, post.pairs, ?_, ?_⟩
  · rw [← order, List.map_map, ← w]
    exact post.mid
  · rw [← order, List.map_map, ← z]
    exact post.delta
  · intro i
    have row := map_row post.pairs i
    exact ⟨row 0, row 1⟩
  · rw [List.map_map, ← order, show decode A ∘ ids = raw.get from (funext rep).symm]

theorem Recovered.views (res : Recovered B raw d C A h ids v) :
    List.ofFn (Edge.tableView v B.outW (v 22).toNat m) = (selectPairs raw d).map (C.midRow h) ∧
    List.ofFn (Edge.tableView v B.outZ (v 22).toNat m) = (selectPairs raw d).map C.diffRow ∧
    List.ofFn (Edge.tableView v B.outIDs (v 22).toNat 2) = (positions raw d).map (idTable ids) :=
  ⟨res.mid.view, res.delta.view, res.pairs.view⟩

/-- Decoding the two integer words actually present at each output rank
recovers the selected coefficient pair, with all repetitions retained. -/
theorem Recovered.readIDs (res : Recovered B raw d C A h ids v) :
    ∃ valid : LabelMaterial.InRange v B.outIDs (v 22).toNat u,
      let ps := List.ofFn (LabelMaterial.readIds v B.outIDs (v 22).toNat u valid)
      ps = (positions raw d).map ids ∧ ps.map (decode A) = selectPairs raw d := by
  have eq : (v 22).toNat = (positions raw d).length := by
    rw [res.count, Int.toNat_natCast, positions_length]
  rw [eq]
  have valid : LabelMaterial.InRange v B.outIDs (positions raw d).length u := by
    intro i
    rw [(res.idsAt i).1, (res.idsAt i).2]
    exact ⟨⟨by omega, by exact_mod_cast (ids ((positions raw d).get i)).1.isLt⟩,
      ⟨by omega, by exact_mod_cast (ids ((positions raw d).get i)).2.isLt⟩⟩
  have read : LabelMaterial.readIds v B.outIDs (positions raw d).length u valid =
      ids ∘ (positions raw d).get := by
    funext i
    apply Prod.ext <;> apply Fin.ext <;>
      simp only [LabelMaterial.readIds, (res.idsAt i).1, (res.idsAt i).2, Int.toNat_natCast]
  refine ⟨valid, ?_⟩
  dsimp only
  rw [read, ← List.map_ofFn, List.ofFn_get]
  exact ⟨rfl, res.decodeIDs⟩

#print axioms connect
#print axioms width
#print axioms decode
#print axioms material_fits
#print axioms common_handoff
#print axioms recover
#print axioms Recovered.views
#print axioms Recovered.readIDs

end CVPRelease.GroupSlice
