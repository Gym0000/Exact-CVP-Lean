import ExactCVP.ReleaseDedupPayloadGroup

/-! # Independent midpoint and difference tables for one group -/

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

/-- Entry shared by the two projections. All reads are from the indicated
resident slice, in order, with no uniqueness or positivity premises. -/
theorem group_run (lay : Layout W B src dst r m) (args : Args s B src dst r m w)
    (rows : TableAt s B.source X) (pairs : IdsAt s src ids)
    (project : ∀ i, X i = g (interpret A (ids i)))
    (fit : FitsTable w X) (hw : DistinctRows.width r m w ≤ W.width)
    (hu : u.size ≤ (W.env 0).width) :
    Runs W dedupPayload s (ticksFor r m w (chosen w X).length)
      (writes B dst r m (chosen w X).length) (GroupResult s B src dst w A ids g X) := by
  apply (dedupPayload_run_precise lay ⟨args, rows, ids_table.mp pairs⟩ fit hw
    (ids_fit ids hu)).result
  exact fun _ _ res => res.groupResult project

/-- Deduplicate the resident W' rows using their signed values alone. -/
theorem W'_run (lay : Layout W B src dst r m) (args : Args s B src dst r m w)
    (rows : TableAt s B.source (mids C A h ids)) (pairs : IdsAt s src ids)
    (fit : FitsTable w (mids C A h ids)) (hw : DistinctRows.width r m w ≤ W.width)
    (hu : u.size ≤ (W.env 0).width) :
    let X := mids C A h ids
    Runs W dedupPayload s (ticksFor r m w (chosen w X).length)
      (writes B dst r m (chosen w X).length) (GroupResult s B src dst w A ids (C.midRow h) X) :=
  group_run lay args rows pairs (fun _ => rfl) fit hw hu

/-- Deduplicate the resident Z' rows with their own last positions. -/
theorem Z'_run (lay : Layout W B src dst r m) (args : Args s B src dst r m w)
    (rows : TableAt s B.source (deltas C A ids)) (pairs : IdsAt s src ids)
    (fit : FitsTable w (deltas C A ids)) (hw : DistinctRows.width r m w ≤ W.width)
    (hu : u.size ≤ (W.env 0).width) :
    let X := deltas C A ids
    Runs W dedupPayload s (ticksFor r m w (chosen w X).length)
      (writes B dst r m (chosen w X).length) (GroupResult s B src dst w A ids C.diffRow X) :=
  group_run lay args rows pairs (fun _ => rfl) fit hw hu

/-- The reference rectangle uses the exact coefficient pairs obtained by
looking up the two dense physical ID arrays separately. -/
theorem rectangle {B' : Bases} {src' dst' w' : ℕ} {s' z' : Mem}
    (left : GroupResult s B src dst w A ids (C.midRow h) (mids C A h ids) z)
    (right : GroupResult s' B' src' dst' w' A ids C.diffRow (deltas C A ids) z')
    (ys : List (Spec.Coeff n))
    (hw : 0 < (keepRows (C.midRow h) (group A ids)).length)
    (hz : 0 < (keepRows C.diffRow (group A ids)).length) (hy : 0 < ys.length) :
    let R := C.rectangle h (group A ids) ys hw hz hy
    TableAt z B.dest (R.wRows C h) ∧ TableAt z' B'.dest (R.zRows C) ∧
    (∀ j, ∃ i : Fin r, z (B.ids+j.val) = (i.val : ℤ) ∧
      z (dst+j.val*2) = ((ids i).1.val : ℤ) ∧ z (dst+j.val*2+1) = ((ids i).2.val : ℤ) ∧
      interpret A (ids i) = R.midPair j) ∧
    (∀ j, ∃ i : Fin r, z' (B'.ids+j.val) = (i.val : ℤ) ∧
      z' (dst'+j.val*2) = ((ids i).1.val : ℤ) ∧ z' (dst'+j.val*2+1) = ((ids i).2.val : ℤ) ∧
      interpret A (ids i) = R.diffPair j) := by
  refine ⟨fun j => materialized_at left.rows j, fun j => materialized_at right.rows j, ?_, ?_⟩
  · intro j
    obtain ⟨i, pos, eq, a, b, _⟩ := left.read j
    exact ⟨i, pos, a, b, eq⟩
  · intro j
    obtain ⟨i, pos, eq, a, b, _⟩ := right.read j
    exact ⟨i, pos, a, b, eq⟩

/-- A common label on the incoming group is inherited by every cross
product of retained IDs, without any constraint on shared representatives. -/
theorem compatible (A : IntTable u n) (ids : Pairs r u) (C : Cleared m n) (h : Fin n → ℤ)
    {d : Spec.Coeff n} (labels : ∀ i, Twice.label (A (ids i).1) (A (ids i).2) = d)
    (a : Fin u × Fin u) (ha : a ∈ representatives A ids (C.midRow h))
    (b : Fin u × Fin u) (hb : b ∈ representatives A ids C.diffRow) :
    Twice.label (A a.1) (A a.2) = Twice.label (A b.1) (A b.2) := by
  have all (p : Fin u × Fin u) (hp : p ∈ List.ofFn ids) : Twice.label (A p.1) (A p.2) = d := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact labels i
  exact (all _ (Twice.keepRows_subset _ _ ha)).trans (all _ (Twice.keepRows_subset _ _ hb)).symm

#print axioms group_run
#print axioms W'_run
#print axioms Z'_run
#print axioms rectangle
#print axioms compatible

end CVPRelease.DedupPayload

