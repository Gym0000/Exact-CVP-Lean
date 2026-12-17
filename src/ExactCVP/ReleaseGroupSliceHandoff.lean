import ExactCVP.ReleaseGroupSliceMaterial

/-! # The extraction contract at the chosen-key interface -/

namespace CVPRelease.GroupSlice

open LinftySVP.Algorithm (Memory Program State)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Spec (Coeff)
open Twice (Pair selectPairs)
open TileRows (chosen)
open LabelMaterial (Pairs mids deltas idTable)

variable {W : Window} {u m n j w sorted desc tab stop bitsN c L : ℕ}
  {s v : Memory} {P : Program} {t : State}
  {raw : List (Pair n)} {f : Fin raw.length → ℕ} {d : Coeff n}
  {b : LabelMaterial.Bases} {o : Destinations} {B : Bases}
  {A : IntTable u n} {h : Coeff n} {ids : Pairs raw.length u} {C : Twice.Cleared m n}

/-- A composable result for the two independent downstream projections.
The same physical positions witness both projections and the ID payload. -/
structure Delivered (B : Bases) (raw : List (Pair n)) (j : ℕ) (d : Coeff n)
    (C : Twice.Cleared m n) (A : IntTable u n) (h : Coeff n) (ids : Pairs raw.length u)
    (s v : Memory) : Prop extends Recovered B raw d C A h ids v where
  physical : Result B (chosen raw).length j (offset B j s)
    (mids C A h ids) (deltas C A ids) (idTable ids) (positions raw d) s v

/-- Simultaneous provenance at a single rank. The pair of output IDs
points into the original coefficient table, even if two rows there agree. -/
theorem Delivered.at_rank (h0 : Delivered B raw j d C A h ids s v)
    (rep : Represents raw A ids) (i : Fin (positions raw d).length) :
    let t := (positions raw d).get i
    let p := ids t
    v (B.sorted+(v 216).toNat+i.val) = (t.val : ℤ) ∧
    v (B.outIDs+i.val*2) = (p.1.val : ℤ) ∧
    v (B.outIDs+i.val*2+1) = (p.2.val : ℤ) ∧
    raw.get t = (A p.1, A p.2) ∧ TileRows.key (raw.get t) = d ∧
    (∀ e : Fin m, v (B.outW+i.val*m+e.val) = C.W' h (A p.1) (A p.2) e) ∧
    (∀ e : Fin m, v (B.outZ+i.val*m+e.val) = C.Z' (A p.1) (A p.2) e) := by
  rw [h0.physical.start, Int.toNat_natCast]
  exact ⟨(h0.physical.read i).1, (h0.idsAt i).1, (h0.idsAt i).2, rep _,
    mem_positions.mp (List.get_mem ..), map_row h0.physical.mid i, map_row h0.physical.delta i⟩

/-- Handoff alone supplies the routing. The two pointer equalities here
are discharged by GroupOrder.Result in the direct entry below. -/
theorem handoff_exact (hj : j < (chosen raw).length)
    (hand : GroupOrder.Handoff sorted tab desc raw f s)
    (mat : LabelMaterial.Result b C A h ids s) (rep : Represents raw A ids)
    (ptr : s 201 = (sorted : ℤ)) (base : s 204 = (desc : ℤ)) (req : Request o j s)
    (l : Layout W (connect b sorted desc o) raw.length (chosen raw).length m c)
    (room : (selectPairs raw (chosen raw)[j]).length ≤ c)
    (fit : Fits (W.env 0).width (mids C A h ids) (deltas C A ids) (idTable ids)) :
    let B := connect b sorted desc o
    let d := (chosen raw)[j]
    let k := (selectPairs raw d).length
    ∃ v, Trace W groupSlice s v (ticks k m) (writes B k m)
        (accessLog B j (offset B j s) (mids C A h ids) (deltas C A ids) (idTable ids)
          (positions raw d)) ∧ Delivered B raw j d C A h ids s v := by
  have sl := handoff_slice (B := connect b sorted desc o) hand hj
  obtain ⟨v, path, post⟩ := groupSlice_exact l ((positions_length ..).trans_le room)
    (material_args mat ptr base req) (material_tables mat sorted desc o) sl fit
  rw [positions_length] at path
  exact ⟨v, path, recover post.toCopied sl.positive rep, post⟩

theorem handoff_run (hj : j < (chosen raw).length)
    (hand : GroupOrder.Handoff sorted tab desc raw f s)
    (mat : LabelMaterial.Result b C A h ids s) (rep : Represents raw A ids)
    (ptr : s 201 = (sorted : ℤ)) (base : s 204 = (desc : ℤ)) (req : Request o j s)
    (l : Layout W (connect b sorted desc o) raw.length (chosen raw).length m c)
    (room : (selectPairs raw (chosen raw)[j]).length ≤ c)
    (fit : Fits (W.env 0).width (mids C A h ids) (deltas C A ids) (idTable ids)) :
    let B := connect b sorted desc o
    let d := (chosen raw)[j]
    let k := (selectPairs raw d).length
    Runs W groupSlice s (ticks k m) (writes B k m) (Delivered B raw j d C A h ids s) := by
  obtain ⟨_, path, done⟩ := handoff_exact hj hand mat rep ptr base req l room fit
  exact path.toExactRun.runs done

/-- With raw-count capacities there is no length hypothesis. The saved
pointer registers, key equivalence, exact descriptor and IDs, and the
width of every signed payload word follow from the two previous results
and the original numeric bounds. -/
theorem after_order_run (hj : j < (chosen raw).length)
    (order : GroupOrder.Result b.label sorted tab stop desc bitsN f s)
    (mat : LabelMaterial.Result b C A h ids s) (rep : Represents raw A ids)
    (req : Request o j s)
    (l : Layout W (connect b sorted desc o) raw.length (chosen raw).length m raw.length)
    (bd : LabelMaterial.Bounds w C A h) (wide : width u n w ≤ (W.env 0).width) :
    let B := connect b sorted desc o
    let d := (chosen raw)[j]
    let k := (selectPairs raw d).length
    Runs W groupSlice s (ticks k m) (writes B k m) (Delivered B raw j d C A h ids s) := by
  exact handoff_run hj (common_handoff mat order rep) mat rep order.slots.sorted.saved.args.dest
    order.dest req l ((positions_length ..).symm.trans_le (positions_le ..)) (material_fits bd wide)

/-- In arbitrary enclosing code the prefix frame, indirect access trace
and priced return refer to the very same execution. -/
theorem after_order_placed (hj : j < (chosen raw).length)
    (order : GroupOrder.Result b.label sorted tab stop desc bitsN f t.mem)
    (mat : LabelMaterial.Result b C A h ids t.mem) (rep : Represents raw A ids)
    (req : Request o j t.mem)
    (l : Layout W (connect b sorted desc o) raw.length (chosen raw).length m raw.length)
    (bd : LabelMaterial.Bounds w C A h) (wide : width u n w ≤ (W.env 0).width)
    (live : t.halted = false) (code : At P t.pc (program t.pc)) (limit : t.pc+101 ≤ L) :
    let B := connect b sorted desc o
    let d := (chosen raw)[j]
    let k := (selectPairs raw d).length
    ∃ z, Returned W L B raw.length (chosen raw).length m k P t z ∧
      Delivered B raw j d C A h ids t.mem z.mem ∧
      Chunks.Follows P t (accessLog B j (offset B j t.mem) (mids C A h ids) (deltas C A ids)
        (idTable ids) (positions raw d)) := by
  have hand := common_handoff mat order rep
  have sl := handoff_slice (B := connect b sorted desc o) hand hj
  obtain ⟨z, ret, post, log, _⟩ := groupSlice_placed l (positions_le ..)
    (material_args mat order.slots.sorted.saved.args.dest order.dest req)
    (material_tables mat sorted desc o) sl (material_fits bd wide) live code limit
  rw [positions_length] at ret
  exact ⟨z, ret, ⟨recover post.toCopied sl.positive rep, post⟩, log⟩

/-- Each chosen key is reached by an actual index, without any side
condition that this index be positive. -/
theorem for_key (hd : d ∈ chosen raw)
    (order : GroupOrder.Result b.label sorted tab stop desc bitsN f s)
    (mat : LabelMaterial.Result b C A h ids s) (rep : Represents raw A ids)
    (l : Layout W (connect b sorted desc o) raw.length (chosen raw).length m raw.length)
    (bd : LabelMaterial.Bounds w C A h) (wide : width u n w ≤ (W.env 0).width) :
    ∃ j, ∃ hj : j < (chosen raw).length, (chosen raw)[j] = d ∧
      (Request o j s →
        Runs W groupSlice s (ticks (selectPairs raw d).length m)
          (writes (connect b sorted desc o) (selectPairs raw d).length m)
          (Delivered (connect b sorted desc o) raw j d C A h ids s)) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
  exact ⟨i, hi, rfl, fun req => after_order_run hi order mat rep req l bd wide⟩

#print axioms Delivered.at_rank
#print axioms handoff_exact
#print axioms handoff_run
#print axioms after_order_run
#print axioms after_order_placed
#print axioms for_key

end CVPRelease.GroupSlice
