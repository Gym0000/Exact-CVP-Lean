import ExactCVP.ReleaseGroupBuildSlice

/-! # Consumption of a computed descriptor without reinitialization -/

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

open Twice (Pair selectPairs)
open GroupSlice (positions)

variable {x : Sources} {u r v m n w : ℕ} {s z : Memory}
  {C : Twice.Cleared m n} {A : IntTable u n} {Y : IntTable v n}
  {h : Fin n → ℤ} {p : Pairs r u}

variable {W : Window} {j : ℕ} {y : Memory}

theorem move_handoff {dst tab out : ℕ} {raw : List (Pair n)} {f : Fin raw.length → ℕ}
    (hand : GroupOrder.Handoff dst tab out raw f s) (hd : 256 < dst) (ht : 256 < tab)
    (ho : 256 < out) (fr : SameOutside sliceRegs s y) :
    GroupOrder.Handoff dst tab out raw f y := by
  have keep (i : ℕ) (hi : 256 < i) := fr i (by
    simp only [sliceRegs, Finset.mem_insert, Finset.mem_singleton]
    omega)
  refine ⟨(fr _ (by decide)).trans hand.count, hand.keys, hand.schedule, ?_⟩
  intro i hi
  obtain ⟨lt, key, start, home, count, words, rows⟩ := hand.physical i hi
  exact ⟨lt, key, (keep _ (by omega)).trans start, (keep _ (by omega)).trans home,
    (keep _ (by omega)).trans count, fun a => (keep _ (by omega)).trans (words a), rows⟩

/-- The existing GroupSlice proof applies to the memory reached by
the adapter. The index in 209 is the only extra scalar. -/
theorem slice_after_setup (b : Space x u r v m n) (q : Room W x u r v m n w)
    (endpt : (plan x r v m n).next + sliceSpace r m ≤ W.hi)
    (d : Built (plan x r v m n) C A Y h p s) (a : Bounds w C A Y h)
    (fr : SameOutside sliceRegs s y) (req : GroupSlice.Request ((plan x r v m n).dest r m) j y)
    (hj : j < (chosen (records A p)).length) :
    let B := (plan x r v m n).slice r m
    let raw := records A p
    let key := (chosen raw)[j]
    let k := (selectPairs raw key).length
    ∃ z, ExactRun W GroupSlice.groupSlice y z (GroupSlice.ticks k m) (GroupSlice.writes B k m) ∧
      GroupSlice.Output B j raw key C A h p y z := by
  have old := d.toRows.keep b (slice_keeps _) fr
  have ord := order_layout b q
  have ptr := (fr 201 (by decide)).trans d.order.slots.sorted.saved.args.dest
  have base := (fr 204 (by decide)).trans d.order.dest
  have fit := GroupSlice.material_fits (p := p) a.toBounds (slice_width q)
  have l := slice_layout b (groups_le A p) endpt
  unfold groups at l
  have len := GroupSlice.records_length A p
  generalize eq : records A p = raw at len hj l ⊢
  subst r
  have rep := GroupSlice.represents_iff.mpr eq
  have hand := move_handoff (GroupSlice.common_handoff d.material d.order rep)
    ord.base.buffers.work.high ord.space.high ord.dest.high fr
  obtain ⟨z, path, post⟩ := GroupSlice.handoff_exact hj hand old.material rep ptr base req l
    ((GroupSlice.positions_length ..).symm.trans_le (GroupSlice.positions_le ..)) fit
  exact ⟨z, path.toExactRun, post.output rep⟩

/-- Selected length charged by the continuation, determined by the input stream. -/
def selectedCount (A : IntTable u n) (p : Pairs r u) (j : ℕ) (hj : j < groups A p) :=
  (selectPairs (records A p) ((chosen (records A p))[j]'hj)).length

theorem selected_le (A : IntTable u n) (p : Pairs r u) (j : ℕ) (hj : j < groups A p) :
    selectedCount A p j hj ≤ r :=
  (GroupSlice.positions_length ..).symm.trans_le
    ((GroupSlice.positions_le ..).trans_eq (GroupSlice.records_length A p))

def Plan.takeWrites (l : Plan) (r m k : ℕ) := sliceRegs ∪ GroupSlice.writes (l.slice r m) k m

/-- The return at y is the physical entry to GroupSlice. The other-list
products and all previous high data are preserved when the group is gathered. -/
structure Taken (W : Window) (x : Sources) (C : Twice.Cleared m n) (A : IntTable u n)
    (Y : IntTable v n) (h : Fin n → ℤ) (p : Pairs r u) (j : ℕ) (hj : j < groups A p)
    (s y z : Memory) : Prop where
  setup : ExactRun W (block sliceOps) s y 7 sliceRegs
  request : GroupSlice.Request ((plan x r v m n).dest r m) j y
  output : GroupSlice.Output ((plan x r v m n).slice r m) j (records A p)
    ((chosen (records A p))[j]'hj) C A h p y z
  next : z 249 = (((plan x r v m n).next+sliceSpace r m : ℕ) : ℤ)
  prior : ∀ i, 256 < i → i < (plan x r v m n).next → z i = s i
  other : TableAt z (plan x r v m n).right.out (OtherRows.values C Y h)

theorem take_exact (b : Space x u r v m n) (q : Room W x u r v m n w)
    (endpt : (plan x r v m n).next + sliceSpace r m ≤ W.hi)
    (d : Built (plan x r v m n) C A Y h p s) (a : Bounds w C A Y h)
    (index : s 209 = (j : ℤ)) (hj : j < groups A p) :
    let k := selectedCount A p j hj
    ∃ y z, ExactRun W takeText s z (7+GroupSlice.ticks k m) ((plan x r v m n).takeWrites r m k) ∧
      Taken W x C A Y h p j hj s y z := by
  obtain ⟨y, setup, req, last⟩ := slice_setup b endpt d index
  obtain ⟨z, path, done⟩ := slice_after_setup b q endpt d a setup.frame req hj
  have keep (i : ℕ) (hi : 256 < i) (lt : i < (plan x r v m n).next) : z i = s i := by
    have pre : y i = s i := setup.frame i (by
      simp only [sliceRegs, Finset.mem_insert, Finset.mem_singleton]
      omega)
    refine (done.saved.caller i hi ?_).trans pre
    simp only [GroupSlice.outputs, Plan.slice, GroupSlice.connect, Plan.dest, Finset.mem_union, mem_rg]
    omega
  have next := (done.saved.fixed 249 (by decide) (by decide) (by decide) (by decide)).trans last
  refine ⟨y, z, (setup.enlarge Finset.subset_union_left).seq
    (path.enlarge Finset.subset_union_right), setup, req, done, next, keep, ?_⟩
  intro i t
  have hi := b.start
  have len := Edge.flat_bound i t
  refine (keep _ ?_ ?_).trans (d.other.out i t) <;> simp only [plan] <;> omega

#print axioms move_handoff
#print axioms slice_after_setup
#print axioms selected_le
#print axioms take_exact

end CVPRelease.GroupBuild
