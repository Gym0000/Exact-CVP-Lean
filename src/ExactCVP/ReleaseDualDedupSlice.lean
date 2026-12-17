import ExactCVP.ReleaseDualDedupGroup

/-! # Direct continuation from the extraction return state -/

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

variable {B : GroupSlice.Bases} {raw : List (Pair n)} {all : Pairs raw.length u}
  {j c b : ℕ} {P : Program} {t : State}

/-- Local occurrence i uses precisely the pair at the i-th filtered raw position. -/
def sliceIDs {n u : ℕ} (raw : List (Pair n)) (d : Coeff n) (all : Pairs raw.length u) :=
  all ∘ (GroupSlice.positions raw d).get

/-- All data supplied by an actual extraction, plus the one caller frontier.
Both consumer tables are indexed by the same selected ID stream. -/
structure Provided (B : GroupSlice.Bases) (F : ℕ) {m n u r : ℕ} (C : Cleared m n)
    (A : IntTable u n) (h : Coeff n) (ids : Pairs r u) (ps : List (Pair n))
    (v : Memory) : Prop where
  input : Input B.outW B.outZ B.outIDs F (mids C A h ids) (deltas C A ids) (idTable ids) v
  stream : group A ids = ps
  positive : 0 < ps.length

theorem provided (done : GroupSlice.Delivered B raw j d C A h all s v)
    (free : s 234 = (F : ℤ)) :
    Provided B F C A h (sliceIDs raw d all) (selectPairs raw d) v := by
  have reg := done.physical.args
  have ptr := (done.physical.saved.fixed 234 (by decide) (by decide) (by decide)
    (by decide)).trans free
  refine ⟨⟨⟨done.physical.toCopied.count, reg.dim, reg.outW, reg.outZ, reg.outIDs, ptr⟩,
    GroupSlice.map_row done.physical.mid, GroupSlice.map_row done.physical.delta,
    DedupPayload.ids_table.mp done.idsAt⟩, ?_, done.positive⟩
  rw [sliceIDs, DedupPayload.group_slice, ← List.map_map]
  exact done.decodeIDs

/-- The alternative endpoint uses the filtered *ID list*, without a raw-list
length cast or any inverse lookup of a coefficient vector. -/
theorem provided_output (done : GroupSlice.Output B j raw d C A h ids s v)
    (free : s 234 = (F : ℤ)) :
    Provided B F C A h (GroupSlice.selectedIDs A ids d).get (selectPairs raw d) v := by
  have reg := done.args
  have ptr := (done.saved.fixed 234 (by decide) (by decide) (by decide) (by decide)).trans free
  have cnt := done.count
  have mw := done.mid
  have dz := done.delta
  rw [← done.decodeIDs, List.length_map] at cnt
  rw [← done.decodeIDs, List.map_map] at mw dz
  refine ⟨⟨⟨cnt, reg.dim, reg.outW, reg.outZ, reg.outIDs, ptr⟩,
    DedupPayload.materialized_at mw, DedupPayload.materialized_at dz,
    DedupPayload.ids_table.mp done.payload⟩, ?_, done.positive⟩
  rw [group, ← List.map_ofFn, List.ofFn_get]
  exact done.decodeIDs

theorem slice_layout {N g : ℕ} (l : GroupSlice.Layout W B N g m c)
    (endpt : GroupSlice.top B N g m r ≤ F) : Layout B.outW B.outZ B.outIDs F r m := by
  unfold GroupSlice.top at endpt
  exact ⟨⟨l.outW.high, by omega⟩, ⟨l.outZ.high, by omega⟩, ⟨l.outIDs.high, by omega⟩⟩

theorem Provided.run (a : Provided B F C A h ids ps v)
    (l : Layout B.outW B.outZ B.outIDs F r m) :
    let X := mids C A h ids
    let Y := deltas C A ids
    Runs (window F X Y (idTable ids)) dualDedup v (ticks X Y)
      (writes B.outW B.outZ F X Y) (Group F C A h ids ps) := by
  apply (runs l a.input).result
  exact fun _ _ out => out.groupResult a.stream

theorem Provided.placed (a : Provided B F C A h ids ps t.mem)
    (l : Layout B.outW B.outZ B.outIDs F r m)
    (live : t.halted = false) (code : At P t.pc (program t.pc)) :
    ∃ v k, Returned B.outW B.outZ B.outIDs F (mids C A h ids) (deltas C A ids)
      (idTable ids) P t v k ∧ Group F C A h ids ps v.mem := by
  obtain ⟨v, k, path, post⟩ := DualDedup.placed l a.input live code
  exact ⟨v, k, path, post.groupResult a.stream⟩

/-- The entry PC and memory here are exactly those left by groupSlice.
The free pointer is read from the *pre-extraction* memory. -/
theorem delivered_placed (done : GroupSlice.Delivered B raw j d C A h all s t.mem)
    (l : GroupSlice.Layout W B raw.length (TileRows.chosen raw).length m c)
    (endpt : GroupSlice.top B raw.length (TileRows.chosen raw).length m
      (selectPairs raw d).length ≤ F)
    (free : s 234 = (F : ℤ)) (live : t.halted = false) (code : At P t.pc (program t.pc)) :
    let ids := sliceIDs raw d all
    ∃ v k, Returned B.outW B.outZ B.outIDs F (mids C A h ids) (deltas C A ids)
      (idTable ids) P t v k ∧ Group F C A h ids (selectPairs raw d) v.mem := by
  rw [← GroupSlice.positions_length] at endpt
  exact (provided done free).placed (slice_layout l endpt) live code

theorem output_run (done : GroupSlice.Output B j raw d C A h ids s v)
    (l : GroupSlice.Layout W B r (TileRows.chosen raw).length m c)
    (endpt : GroupSlice.top B r (TileRows.chosen raw).length m (selectPairs raw d).length ≤ F)
    (free : s 234 = (F : ℤ)) :
    let p := (GroupSlice.selectedIDs A ids d).get
    let X := mids C A h p
    let Y := deltas C A p
    Runs (window F X Y (idTable p)) dualDedup v (ticks X Y) (writes B.outW B.outZ F X Y)
      (Group F C A h p (selectPairs raw d)) := by
  rw [← done.decodeIDs, List.length_map] at endpt
  exact (provided_output done free).run (slice_layout l endpt)

/-- Arbitrary cross-pair choices in the output have the selected label. -/
theorem Group.compatible (o : Group F C A h ids (selectPairs raw d) v)
    (i : Fin (keepRows (C.midRow h) (selectPairs raw d)).length)
    (j : Fin (keepRows C.diffRow (selectPairs raw d)).length) :
    let a := ids (o.mid.source i)
    let b := ids (o.delta.source j)
    Twice.label (A a.1) (A a.2) = d ∧ Twice.label (A b.1) (A b.2) = d := by
  have one (g : Pair n → Fin m → ℤ) (j : Fin (keepRows g (selectPairs raw d)).length)
      (p : Fin u × Fin u) (eq : interpret A p = (keepRows g (selectPairs raw d)).get j) :
      Twice.label (A p.1) (A p.2) = d := by
    have mem := Twice.keepRows_subset g _ (List.get_mem _ j)
    rw [← eq] at mem
    exact (Twice.mem_selectPairs.mp mem).2
  exact ⟨one _ _ _ (o.mid.lookup i), one _ _ _ (o.delta.lookup j)⟩

#print axioms sliceIDs
#print axioms provided
#print axioms provided_output
#print axioms slice_layout
#print axioms Provided.run
#print axioms Provided.placed
#print axioms delivered_placed
#print axioms output_run
#print axioms Group.compatible

end CVPRelease.DualDedup
