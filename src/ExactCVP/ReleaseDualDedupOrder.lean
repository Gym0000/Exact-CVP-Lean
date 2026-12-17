import ExactCVP.ReleaseDualDedupPlaced

/-! # Direct composition with the key-order producer in a common caller window -/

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

variable {lb : LabelMaterial.Bases} {o : GroupSlice.Destinations} {sorted tab stop desc : ℕ}

def ordered : Text := .seq GroupOrder.groupOrder pipeline

/-- This stronger integration needs the original payloads only before GroupOrder.
The order program may overwrite other fields of the materialization result. -/
theorem order_then_pipeline (hj : j < (TileRows.chosen raw).length)
    (sort : GroupOrder.Layout W lb.label sorted tab stop desc raw.length n)
    (args : GroupSlice.OrderArgs lb sorted tab stop desc raw.length n s)
    (mat : LabelMaterial.Result lb C A h all s) (rep : GroupSlice.Represents raw A all)
    (req : GroupSlice.Request o j s)
    (safe : GroupSlice.AcrossOrder lb sorted tab stop desc raw.length (TileRows.chosen raw).length m)
    (l : GroupSlice.Layout W (GroupSlice.connect lb sorted desc o) raw.length
      (TileRows.chosen raw).length m raw.length)
    (free : s 234 = (F : ℤ))
    (top : GroupSlice.top (GroupSlice.connect lb sorted desc o) raw.length
      (TileRows.chosen raw).length m (GroupSlice.positions raw (TileRows.chosen raw)[j]).length ≤ F)
    (room : finish F (GroupSlice.positions raw (TileRows.chosen raw)[j]).length m ≤ W.hi)
    (wide : sourceWidth C A h all ≤ W.width)
    (hw : DistinctRows.width (GroupSlice.positions raw (TileRows.chosen raw)[j]).length m
      (dataWidth (mids C A h (sliceIDs raw (TileRows.chosen raw)[j] all))) ≤ W.width)
    (hz : DistinctRows.width (GroupSlice.positions raw (TileRows.chosen raw)[j]).length m
      (dataWidth (deltas C A (sliceIDs raw (TileRows.chosen raw)[j] all))) ≤ W.width) :
    let B := GroupSlice.connect lb sorted desc o
    let d := (TileRows.chosen raw)[j]
    let ids := sliceIDs raw d all
    let X := mids C A h ids
    let Y := deltas C A ids
    Runs W ordered s (GroupOrder.ticks raw.length n + pipelineTicks X Y)
      (GroupOrder.writes sorted tab stop desc raw.length (TileRows.chosen raw).length ∪
        pipelineWrites B F X Y)
      (fun z => ∃ v, GroupOrder.Result lb.label sorted tab stop desc n
        (GroupSlice.packed A all) v ∧ Extracted W B F j raw d C A h all v z) := by
  intro B d ids X Y
  apply (GroupSlice.publish sort args mat rep).seq
  rintro v fr ⟨order, hand⟩
  have := sort.base.buffers.work.high
  have := sort.space.high
  have := sort.scratch.high
  have := sort.dest.high
  have next := (fr 234 (by rw [GroupOrder.mem_writes]; omega)).trans free
  obtain ⟨reg, tables⟩ := GroupSlice.order_frame sort args mat req safe fr
  have sl := GroupSlice.handoff_slice (B := B) hand hj
  have fit := source_fits wide
  obtain ⟨q, first, res⟩ := GroupSlice.groupSlice_exact l (GroupSlice.positions_le raw d)
    reg tables sl fit
  have done : GroupSlice.Delivered B raw j d C A h all v q :=
    ⟨GroupSlice.recover res.toCopied sl.positive rep, res⟩
  obtain ⟨z, k, full, tr, post⟩ := continue_exact (slice_layout l top) first.toExactRun
    (provided done next) room hw hz (fun i e => fit.pairs ((GroupSlice.positions raw d).get i) e)
  exact ⟨z, _, full.steps, Nat.add_le_add_left tr.bound _,
    ⟨v, order, done.positive, post, q, k, done, first.toExactRun, tr, full⟩, full.frame, full.writes⟩

#print axioms ordered
#print axioms order_then_pipeline

end CVPRelease.DualDedup
