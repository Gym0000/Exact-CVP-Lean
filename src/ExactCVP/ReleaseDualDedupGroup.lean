import ExactCVP.ReleaseDualDedupDense

/-! # Interpreting one physical position stream for each projection -/

namespace CVPRelease.DualDedup

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Split (IntTable)
open DedupPayload (autoDedup dataWidth autoTicksFor autoRate)
open LabelMaterial (Pairs IdsAt idTable mids deltas)
open Edge (TableAt FitsTable)

open Spec (Coeff)
open Twice (Pair Cleared keepRows selectPairs)
open DedupPayload (interpret group representatives)
variable {W : Window} {x y p F r m u n a k : ℕ} {s v z : Memory}
  {X Y : IntTable r m} {D : IntTable r 2}

variable {ids : Pairs r u} {A : IntTable u n} {C : Cleared m n} {h d : Coeff n}
  {g : Pair n → Fin m → ℤ} {ps : List (Pair n)}

/-- Projection onto one reference list, recording both the raw and decoded order.
Repeated raw pairs and repeated coefficient rows need no injectivity conditions. -/
structure Projection (F c : ℕ) {u n r m : ℕ} (A : IntTable u n) (ids : Pairs r u)
    (g : Pair n → Fin m → ℤ) (ps : List (Pair n)) (X : IntTable r m) (v : Memory) : Prop where
  dense : Dense F X (idTable ids) v
  project : ∀ i, X i = g (interpret A (ids i))
  order : (kept X).map (interpret A ∘ ids) = keepRows g ps
  raw : (kept X).map ids = representatives A ids g
  length : (kept X).length = (keepRows g ps).length
  count : v c = ((keepRows g ps).length : ℤ)

variable {c : ℕ}

theorem project (out : Dense F X (idTable ids) v) (len : v c = ((kept X).length : ℤ))
    (stream : group A ids = ps) (eq : ∀ i, X i = g (interpret A (ids i))) :
    Projection F c A ids g ps X v := by
  have raw := DedupPayload.payload_ofFn ids (g ∘ interpret A) (DedupPayload.dataWidth_fits X) eq
  have order : (kept X).map (interpret A ∘ ids) = keepRows g ps := by
    rw [← stream]
    exact DedupPayload.payload_ofFn (interpret A ∘ ids) g (DedupPayload.dataWidth_fits X) eq
  have size := congrArg List.length order
  rw [List.length_map] at size
  exact ⟨out, eq, order, raw, size, by rw [← size]; exact len⟩

/-- Rank in the reference table to occurrence number in the *shared* group. -/
def Projection.source (o : Projection F c A ids g ps X v) (j : Fin (keepRows g ps).length) :=
  (kept X).get (j.cast o.length.symm)

theorem Projection.lookup (o : Projection F c A ids g ps X v) (j : Fin (keepRows g ps).length) :
    interpret A (ids (o.source j)) = (keepRows g ps).get j := by
  have hj : j.val < (kept X).length := j.isLt.trans_eq o.length.symm
  have eq := List.getElem_of_eq o.order (show j.val < ((kept X).map (interpret A ∘ ids)).length
    by rw [List.length_map]; exact hj)
  rw [List.getElem_map] at eq
  exact eq

theorem Projection.stable (o : Projection F c A ids g ps X v) : StrictMono o.source :=
  fun _ _ lt => kept_strict X (show Fin.cast o.length.symm _ < Fin.cast o.length.symm _ from lt)

theorem Projection.read (o : Projection F c A ids g ps X v) (j : Fin (keepRows g ps).length) :
    let i := o.source j
    let q := (keepRows g ps).get j
    v (positions F r+j.val) = (i.val : ℤ) ∧
    v (payload F r m+j.val*2) = ((ids i).1.val : ℤ) ∧
    v (payload F r m+j.val*2+1) = ((ids i).2.val : ℤ) ∧
    interpret A (ids i) = q ∧
    (∀ e : Fin m, v (rows F r+j.val*m+e.val) = g q e) ∧
    ∀ a, g (interpret A (ids a)) = g q → a ≤ i := by
  let k := j.cast o.length.symm
  have val : X (o.source j) = g ((keepRows g ps).get j) :=
    (o.project _).trans (congrArg g (o.lookup j))
  exact ⟨o.dense.pos k, (o.dense.typed k).1, (o.dense.typed k).2, o.lookup j,
    fun e => (o.dense.data k e).trans (congrFun val e),
    fun a ha => greatest X k a ((o.project a).trans (ha.trans val.symm))⟩

theorem Projection.data (o : Projection F c A ids g ps X v) :
    TableAt v (rows F r) (g ∘ (keepRows g ps).get) :=
  fun j => (o.read j).2.2.2.2.1

theorem Projection.idsAt (o : Projection F c A ids g ps X v) :
    IdsAt v (payload F r m) (ids ∘ o.source) :=
  fun j => o.dense.typed (j.cast o.length.symm)

theorem Projection.representatives (o : Projection F c A ids g ps X v) :
    IdsAt v (payload F r m) (DedupPayload.representatives A ids g).get ∧
    (DedupPayload.representatives A ids g).map (interpret A) = keepRows g ps := by
  rw [← o.raw]
  refine ⟨?_, by rw [List.map_map, o.order]⟩
  intro j
  have hj : j.val < (kept X).length := by simpa using j.isLt
  simpa [List.get_eq_getElem] using o.dense.typed ⟨j.val,hj⟩

/-- Both projections refer to the same coefficient stream and ID function. -/
structure Group (F : ℕ) {m n u r : ℕ} (C : Cleared m n) (A : IntTable u n) (h : Coeff n)
    (ids : Pairs r u) (ps : List (Pair n)) (v : Memory) : Prop where
  physical : Result F (mids C A h ids) (deltas C A ids) (idTable ids) v
  stream : group A ids = ps
  mid : Projection F 235 A ids (C.midRow h) ps (mids C A h ids) v
  delta : Projection (advance F r m) 22 A ids C.diffRow ps (deltas C A ids) v

theorem Result.groupResult
    (out : Result F (mids C A h ids) (deltas C A ids) (idTable ids) v)
    (stream : group A ids = ps) : Group F C A h ids ps v :=
  ⟨out, stream, project out.mid out.w.count stream (fun _ => rfl),
    project out.delta out.z.count stream (fun _ => rfl)⟩

theorem group_run (l : Layout x y p F r m) (args : Args x y p F r m s)
    (mid : TableAt s x (mids C A h ids)) (delta : TableAt s y (deltas C A ids))
    (pairs : IdsAt s p ids) :
    let X := mids C A h ids
    let Y := deltas C A ids
    Runs (window F X Y (idTable ids)) dualDedup s (ticks X Y) (writes x y F X Y)
      (Group F C A h ids (group A ids)) := by
  apply (runs l ⟨args, mid, delta, DedupPayload.ids_table.mp pairs⟩).result
  exact fun _ _ out => out.groupResult rfl

/-- Recovery data are indexed by the two independently derived reference lengths. -/
def Group.arrays (o : Group F C A h ids ps v) :
    RecoverRows.Arrays n (keepRows (C.midRow h) ps).length (keepRows C.diffRow ps).length u :=
  ⟨A, ids ∘ o.mid.source, ids ∘ o.delta.source⟩

theorem Group.rectangle (o : Group F C A h ids ps v) (ys : List (Coeff n))
    (pos : 0 < ps.length) (hy : 0 < ys.length) :
    let R := C.rectangle h ps ys (RecoverRows.keep_pos (C.midRow h) pos)
      (RecoverRows.keep_pos C.diffRow pos) hy
    TableAt v (v 236).toNat (R.wRows C h) ∧ TableAt v (v 217).toNat (R.zRows C) ∧
    RecoverRows.IDs v (v 237).toNat o.arrays.mid ∧
    RecoverRows.IDs v (v 221).toNat o.arrays.diff ∧
    RecoverRows.Represents o.arrays R ∧
    v 235 = ((keepRows (C.midRow h) ps).length : ℤ) ∧
    v 22 = ((keepRows C.diffRow ps).length : ℤ) := by
  simp only [o.physical.w.dest, o.physical.z.dest, o.physical.w.ids, o.physical.z.ids,
    Int.toNat_natCast]
  exact ⟨o.mid.data, o.delta.data, o.mid.idsAt, o.delta.idsAt,
    ⟨o.mid.lookup, o.delta.lookup⟩, o.mid.count, o.delta.count⟩

#print axioms project
#print axioms Projection.source
#print axioms Projection.lookup
#print axioms Projection.data
#print axioms Projection.idsAt
#print axioms Projection.read
#print axioms Projection.stable
#print axioms Projection.representatives
#print axioms Result.groupResult
#print axioms group_run
#print axioms Group.arrays
#print axioms Group.rectangle

end CVPRelease.DualDedup
