import ExactCVP.ReleaseDedupPayloadPlaced

/-! # Ordered slices and interpretation of physical ID pairs -/

namespace CVPRelease.DedupPayload

open LinftySVP.Algorithm
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, run → execute,
  addressBits → addrBits, bits → bitCount
open Split (IntTable)
open DistinctRows (Bases chosen Materialized workspace)
open Edge (TableAt FitsTable)

variable {W : Window} {B : Bases} {src dst r m w k : ℕ} {s v z : Mem}
  {X : IntTable r m} {Y : IntTable r 2}
open LabelMaterial (Pairs IdsAt idTable mids deltas)
open Twice (Pair keepRows Cleared)

variable {u n : ℕ} {ids : Pairs r u} {A : IntTable u n} {C : Cleared m n} {h : Fin n → ℤ}
  {g : Pair n → Fin m → ℤ}

/-- Source IDs index the supplied coefficient array, in its original order. -/
def interpret (A : IntTable u n) (p : Fin u × Fin u) : Pair n := (A p.1, A p.2)

def group (A : IntTable u n) (ids : Pairs r u) := List.ofFn (interpret A ∘ ids)

def pairWords (p : Fin u × Fin u) (j : Fin 2) : ℤ :=
  if j.val = 0 then (p.1.val : ℤ) else (p.2.val : ℤ)

/-- This reference operation compares projected rows, keeping both IDs.
It never compares indices or coefficient pairs to break ties. -/
def representatives (A : IntTable u n) (ids : Pairs r u) (g : Pair n → Fin m → ℤ) :=
  keepRows (g ∘ interpret A) (List.ofFn ids)

theorem ids_table : IdsAt s src ids ↔ TableAt s src (idTable ids) := by
  constructor
  · intro h i j
    fin_cases j
    · exact (h i).1
    · exact (h i).2
  · intro h i
    exact ⟨h i 0, h i 1⟩

theorem ids_fit (ids : Pairs r u) (wide : u.size ≤ w) : FitsTable w (idTable ids) := by
  intro i j
  unfold idTable
  split
  · exact (Nat.size_le_size (ids i).1.isLt.le).trans wide
  · exact (Nat.size_le_size (ids i).2.isLt.le).trans wide

/-- When source positions are addresses, the machine already pays for
their width in its address allowance. -/
theorem ids_address (ids : Pairs r u) (bound : u ≤ W.hi) :
    FitsTable (W.env 0).width (idTable ids) := ids_fit ids (address_word bound)

theorem ids_materialized {xs : List (Fin u × Fin u)}
    (mat : Materialized z dst (xs.map pairWords)) : IdsAt z dst xs.get :=
  fun j => ⟨materialized_at mat j 0, materialized_at mat j 1⟩

/-- The same selected positions specify the retained raw IDs and their
coefficient interpretation. In particular repeated and aliased IDs are valid. -/
structure GroupResult (s : Mem) (B : Bases) (src dst w : ℕ) (A : IntTable u n)
    (ids : Pairs r u) (g : Pair n → Fin m → ℤ) (X : IntTable r m) (z : Mem) : Prop where
  physical : Result s B src dst w X (idTable ids) z
  project : ∀ i, X i = g (interpret A (ids i))
  idOrder : (chosen w X).map ids = representatives A ids g
  pairOrder : (chosen w X).map (interpret A ∘ ids) = keepRows g (group A ids)
  decode : (representatives A ids g).map (interpret A) = keepRows g (group A ids)
  count : z 22 = ((keepRows g (group A ids)).length : ℤ)
  payload : IdsAt z dst (representatives A ids g).get
  rows : Materialized z B.dest ((keepRows g (group A ids)).map g)
  indexes : StableLast.Indexes z B.ids (interpret A ∘ ids) (fun a b => g a ≠ g b)
    (keepRows g (group A ids))

theorem Result.groupResult (res : Result s B src dst w X (idTable ids) z)
    (eq : ∀ i, X i = g (interpret A (ids i))) : GroupResult s B src dst w A ids g X z := by
  obtain ⟨raw, _, _, words⟩ :=
    res.projection ids (g ∘ interpret A) pairWords eq (fun _ => rfl)
  have order : (chosen w X).map (interpret A ∘ ids) = keepRows g (group A ids) :=
    payload_ofFn (interpret A ∘ ids) g res.fit eq
  have map : (representatives A ids g).map (interpret A) = keepRows g (group A ids) := by
    rw [representatives, ← raw, List.map_map, order]
  have index := res.selected.indexes (interpret A ∘ ids) (r := fun a b => g a ≠ g b)
    (fun i j ne e => ne ((PackRows.keys_eq_iff res.fit i j).mpr (by rw [eq, eq]; exact e))) order
  refine ⟨res, eq, raw, order, map, index.count, ids_materialized words, ?_, index⟩
  rw [← order, List.map_map, ← (show X = g ∘ interpret A ∘ ids from funext eq)]
  exact res.rows

/-- Read any output rank by the reference list. The position of the
representative is maximal even among different pairs with the same image. -/
theorem GroupResult.read (res : GroupResult s B src dst w A ids g X z)
    (j : Fin (keepRows g (group A ids)).length) :
    let p := (keepRows g (group A ids)).get j
    ∃ i : Fin r, z (B.ids+j.val) = (i.val : ℤ) ∧ interpret A (ids i) = p ∧
      z (dst+j.val*2) = ((ids i).1.val : ℤ) ∧ z (dst+j.val*2+1) = ((ids i).2.val : ℤ) ∧
      (∀ c : Fin m, z (B.dest+j.val*m+c.val) = g p c) ∧
      ∀ a, g (interpret A (ids a)) = g p → a ≤ i := by
  obtain ⟨i, pos, eq, last⟩ := res.indexes.read j
  have len : (chosen w X).length = (keepRows g (group A ids)).length := by
    simpa only [List.length_map] using congrArg List.length res.pairOrder
  let k : Fin (chosen w X).length := ⟨j.val, len.symm ▸ j.isLt⟩
  obtain ⟨word, _, left, right, _⟩ := res.physical.read k
  have same : (chosen w X).get k = i := Fin.ext (Int.ofNat_inj.mp (word.symm.trans pos))
  rw [same] at left right
  refine ⟨i, pos, eq, left, right, materialized_at res.rows j, ?_⟩
  intro a ha
  exact le_of_not_gt (fun gt => last a gt ((congrArg g eq).trans ha.symm))

/-- The logical input of a gathered slice is the ordered map of the slice's
positions. Positions themselves need not be unique. -/
theorem group_slice {N : ℕ} (all : Pairs N u) (positions : List (Fin N)) (A : IntTable u n) :
    group A (all ∘ positions.get) = positions.map (interpret A ∘ all) := by
  change List.ofFn ((interpret A ∘ all) ∘ positions.get) = _
  rw [← List.map_ofFn, List.ofFn_get]

/-- In the key-order interface the slice interpretation is exactly the
original-order filter of coefficient pairs for the requested key. -/
theorem group_key_slice {raw : List (Pair n)} {f : Fin raw.length → ℕ}
    (all : Pairs raw.length u) (rep : ∀ i, interpret A (all i) = raw.get i)
    (same : ∀ i j, f i = f j ↔ TileRows.key (raw.get i) = TileRows.key (raw.get j))
    (i : Fin raw.length) :
    group A (all ∘ (Pilot.B.ids f (f i)).get) =
      Twice.selectPairs raw (TileRows.key (raw.get i)) := by
  rw [group_slice, show interpret A ∘ all = raw.get from funext rep, KeyOrder.group same i]

#print axioms pairWords
#print axioms ids_table
#print axioms ids_fit
#print axioms ids_address
#print axioms ids_materialized
#print axioms group_slice
#print axioms interpret
#print axioms group
#print axioms representatives
#print axioms Result.groupResult
#print axioms GroupResult.read
#print axioms group_key_slice

end CVPRelease.DedupPayload
