import ExactCVP.ReleaseGroupSliceSpace

/-!
# Composition at the boundary with the existing producer

This optional composition theorem accounts separately for the upstream
GroupOrder call. The order result and the extraction start share a single
state, including all registers. No interposed memory update is used.
-/

namespace CVPRelease.GroupSlice

open LinftySVP.Algorithm (Memory)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Spec (Coeff)
open Twice (Pair selectPairs)
open TileRows (chosen key)
open LabelMaterial (Pairs mids deltas idTable)

variable {W : Window} {u r g m n j w sorted desc tab stop : ℕ} {s v : Memory}
  {raw : List (Pair n)} {b : LabelMaterial.Bases} {o : Destinations}
  {A : IntTable u n} {h : Coeff n} {ids : Pairs raw.length u} {C : Twice.Cleared m n}

/-- Registers of the earlier GroupOrder call. Its ID, scratch, dictionary
and descriptor buffers are unrestricted on entry. -/
structure OrderArgs (b : LabelMaterial.Bases) (sorted tab stop desc r n : ℕ) (s : Memory) : Prop where
  keys : s 200 = (b.label : ℤ)
  sorted : s 201 = (sorted : ℤ)
  rows : s 202 = (r : ℤ)
  desc : s 204 = (desc : ℤ)
  bits : s 206 = (n : ℤ)
  tab : s 207 = (tab : ℤ)
  stop : s 208 = (stop : ℤ)

/-- Natural representation of the already materialized signed key word. -/
def packed (A : IntTable u n) (p : Pairs r u) (i : Fin r) : ℕ :=
  (LabelMaterial.keys A p i).toNat

theorem packed_eq (A : IntTable u n) (p : Pairs r u) (i : Fin r) :
    (packed A p i : ℤ) = LabelMaterial.keys A p i :=
  Int.toNat_of_nonneg (LabelMaterial.pack_bounds (LabelMaterial.diffs A p i) 0).1

theorem packed_lt (A : IntTable u n) (p : Pairs r u) (i : Fin r) : packed A p i < 2^n := by
  have bound : (packed A p i : ℤ) < 2^n := by
    rw [packed_eq]
    exact (LabelMaterial.pack_bounds (LabelMaterial.diffs A p i) 0).2
  exact_mod_cast bound

theorem packed_same (rep : Represents raw A ids) (i l : Fin raw.length) :
    packed A ids i = packed A ids l ↔ key (raw.get i) = key (raw.get l) := by
  rw [← Int.natCast_inj, packed_eq, packed_eq, rep i, rep l]
  exact LabelMaterial.keys_iff A ids i l

theorem publish (l : GroupOrder.Layout W b.label sorted tab stop desc raw.length n)
    (args : OrderArgs b sorted tab stop desc raw.length n s)
    (mat : LabelMaterial.Result b C A h ids s) (rep : Represents raw A ids) :
    Runs W GroupOrder.groupOrder s (GroupOrder.ticks raw.length n)
      (GroupOrder.writes sorted tab stop desc raw.length (chosen raw).length)
      (fun v => GroupOrder.Result b.label sorted tab stop desc n (packed A ids) v ∧
        GroupOrder.Handoff sorted tab desc raw (packed A ids) v) :=
  GroupOrder.groupOrder_keys_run (packed_same rep) l (packed_lt A ids)
    ⟨args.keys, args.sorted, args.rows, args.desc, args.bits, args.tab, args.stop,
      fun i => (mat.material.label i).trans (packed_eq A ids i).symm⟩

/-- The only high payloads the producer must leave live for this consumer. -/
structure AcrossOrder (b : LabelMaterial.Bases) (sorted tab stop desc r g m : ℕ) : Prop where
  mid : Disjoint (rg b.mid (r*m)) (GroupOrder.writes sorted tab stop desc r g)
  delta : Disjoint (rg b.delta (r*m)) (GroupOrder.writes sorted tab stop desc r g)
  pairs : Disjoint (rg b.ids (r*2)) (GroupOrder.writes sorted tab stop desc r g)

theorem order_frame (l : GroupOrder.Layout W b.label sorted tab stop desc raw.length n)
    (args : OrderArgs b sorted tab stop desc raw.length n s)
    (mat : LabelMaterial.Result b C A h ids s) (req : Request o j s)
    (free : AcrossOrder b sorted tab stop desc raw.length g m)
    (fr : SameOutside (GroupOrder.writes sorted tab stop desc raw.length g) s v) :
    Args (connect b sorted desc o) raw.length m j v ∧
    Tables (connect b sorted desc o) (mids C A h ids) (deltas C A ids) (idTable ids) v := by
  have := l.base.buffers.work.high
  have := l.space.high
  have := l.scratch.high
  have := l.dest.high
  have reg (i : ℕ) (hi : i = 201 ∨ i = 204 ∨ 209 ≤ i ∧ i < 256) : v i = s i :=
    fr _ (by rw [GroupOrder.mem_writes]; omega)
  have a := material_args mat args.sorted args.desc req
  have data := material_tables mat sorted desc o
  refine ⟨⟨(reg _ (by decide)).trans a.sorted, (reg _ (by decide)).trans a.desc,
    (reg _ (by decide)).trans a.index, (reg _ (by decide)).trans a.dim,
    (reg _ (by decide)).trans a.rows, (reg _ (by decide)).trans a.pairs,
    (reg _ (by decide)).trans a.mid, (reg _ (by decide)).trans a.delta,
    (reg _ (by decide)).trans a.outW, (reg _ (by decide)).trans a.outZ,
    (reg _ (by decide)).trans a.outIDs⟩,
    LabelMaterial.keepTable data.mid free.mid fr, LabelMaterial.keepTable data.delta free.delta fr,
    LabelMaterial.keepTable data.pairs free.pairs fr⟩

/-- A single execution of the verified producer followed immediately by
the extraction. The internal witness records the producer's physical return
and the exact charged extraction suffix from that memory. -/
theorem order_then_slice (hj : j < (chosen raw).length)
    (sort : GroupOrder.Layout W b.label sorted tab stop desc raw.length n)
    (args : OrderArgs b sorted tab stop desc raw.length n s)
    (mat : LabelMaterial.Result b C A h ids s) (rep : Represents raw A ids) (req : Request o j s)
    (free : AcrossOrder b sorted tab stop desc raw.length (chosen raw).length m)
    (l : Layout W (connect b sorted desc o) raw.length (chosen raw).length m raw.length)
    (bd : LabelMaterial.Bounds w C A h) (wide : width u n w ≤ (W.env 0).width) :
    let B := connect b sorted desc o
    let d := (chosen raw)[j]
    let k := (selectPairs raw d).length
    Runs W (.seq GroupOrder.groupOrder groupSlice) s (GroupOrder.ticks raw.length n + ticks k m)
      (GroupOrder.writes sorted tab stop desc raw.length (chosen raw).length ∪ writes B k m)
      (fun z => ∃ v,
        GroupOrder.Result b.label sorted tab stop desc n (packed A ids) v ∧
        GroupOrder.Handoff sorted tab desc raw (packed A ids) v ∧
        Trace W groupSlice v z (ticks k m) (writes B k m)
          (accessLog B j (offset B j v) (mids C A h ids) (deltas C A ids) (idTable ids)
            (positions raw d)) ∧ Delivered B raw j d C A h ids v z) := by
  apply (publish sort args mat rep).seq
  rintro v fr ⟨order, hand⟩
  obtain ⟨reg, tables⟩ := order_frame sort args mat req free fr
  have sl := handoff_slice (B := connect b sorted desc o) hand hj
  obtain ⟨z, path, post⟩ := groupSlice_exact l (positions_le ..) reg tables sl (material_fits bd wide)
  rw [positions_length] at path
  exact path.toExactRun.runs ⟨v, order, hand, path, recover post.toCopied sl.positive rep, post⟩

#print axioms packed
#print axioms packed_same
#print axioms publish
#print axioms order_frame
#print axioms order_then_slice

end CVPRelease.GroupSlice
