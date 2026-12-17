import ExactCVP.ReleaseDualDedupSlice

/-! # Extraction followed immediately by both automatic entries -/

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

/-- The PC after the restore at the end of extraction is already the entry of
dualDedup. In particular there is no external installation of the group count. -/
def pipeline : Text := .seq GroupSlice.groupSlice dualDedup
def pipelineProgram (pc : ℕ) : Program := fragment ctl (lowered pipeline) pc
theorem pipeline_clean : coinFree (lowered pipeline) = true := rfl
theorem pipeline_size : (lowered pipeline).size = 764 := rfl
theorem pipeline_length (pc : ℕ) : (pipelineProgram pc).length = 764 := by
  rw [pipelineProgram, LinftySVP.Algorithm.Structured.fragment_length, pipeline_size]

def pipelineTicks (X Y : IntTable r m) := GroupSlice.ticks r m + ticks X Y
def pipelineWrites (B : GroupSlice.Bases) (F : ℕ) (X Y : IntTable r m) :=
  GroupSlice.writes B r m ∪ writes B.outW B.outZ F X Y

/-- Only the bit widths of the extraction inputs enter the analysis, even
when the number of unselected records is much larger than the selected length. -/
def sourceWidth (C : Cleared m n) (A : IntTable u n) (h : Coeff n) (ids : Pairs r u) :=
  max (max (dataWidth (mids C A h ids)) (dataWidth (deltas C A ids))) (dataWidth (idTable ids))

def pipelineWindow (F : ℕ) (X Y : IntTable r m) (b : ℕ) : Window :=
  ⟨258, finish F r m, max (DistinctRows.width r m (max (dataWidth X) (dataWidth Y))) b, by decide⟩

theorem source_fits (le : sourceWidth C A h ids ≤ W.width) :
    GroupSlice.Fits (W.env 0).width (mids C A h ids) (deltas C A ids) (idTable ids) := by
  unfold sourceWidth at le
  obtain ⟨rows, pairs⟩ := max_le_iff.mp le
  obtain ⟨mid, diff⟩ := max_le_iff.mp rows
  exact ⟨fun i e => data_word (DedupPayload.dataWidth_le_iff.mp mid i e),
    fun i e => data_word (DedupPayload.dataWidth_le_iff.mp diff i e),
    fun i e => data_word (DedupPayload.dataWidth_le_iff.mp pairs i e)⟩

theorem relocate {U : Window} {N g : ℕ} (l : GroupSlice.Layout W B N g m c)
    (room : r ≤ c) (bound : GroupSlice.top B N g m r ≤ U.hi) :
    GroupSlice.Layout U B N g m r := by
  have localLayout := l.localize room U.width
  have lift {p k : ℕ} (a : StableLast.Area
      (GroupSlice.meter (GroupSlice.top B N g m r) U.width) p k) : StableLast.Area U p k :=
    ⟨a.high, a.bound.trans bound⟩
  exact ⟨lift localLayout.mid, lift localLayout.delta, lift localLayout.pairs,
    lift localLayout.sorted, lift localLayout.desc, lift localLayout.outW, lift localLayout.outZ,
    lift localLayout.outIDs, localLayout.free, localLayout.wz, localLayout.wi, localLayout.zi⟩

/-- Exact composition with a previously certified extraction. No keyed order,
width, or storage information is read from a second copy of the source state. -/
theorem continue_exact (l : Layout B.outW B.outZ B.outIDs F r m)
    (first : Edge.ExactRun W GroupSlice.groupSlice s v (GroupSlice.ticks r m)
      (GroupSlice.writes B r m))
    (a : Provided B F C A h ids ps v)
    (endpt : finish F r m ≤ W.hi)
    (hw : DistinctRows.width r m (dataWidth (mids C A h ids)) ≤ W.width)
    (hz : DistinctRows.width r m (dataWidth (deltas C A ids)) ≤ W.width)
    (wide : FitsTable (W.env 0).width (idTable ids)) :
    let X := mids C A h ids
    let Y := deltas C A ids
    ∃ z k, Edge.ExactRun W pipeline s z (GroupSlice.ticks r m+k) (pipelineWrites B F X Y) ∧
      Trace W B.outW B.outZ B.outIDs F X Y (idTable ids) v z k ∧ Group F C A h ids ps z := by
  obtain ⟨z, k, tr⟩ := exact_in l a.input endpt hw hz wide
  exact ⟨z, k, append_exact first tr.path, tr, tr.result.groupResult a.stream⟩

/-- A witness of the real breakpoint, with the same memory for the output of
the extraction and the input to the two scans. -/
structure Extracted (W : Window) (B : GroupSlice.Bases) (F j : ℕ) {m n u : ℕ}
    (raw : List (Pair n)) (d : Coeff n) (C : Cleared m n) (A : IntTable u n) (h : Coeff n)
    (all : Pairs raw.length u) (s z : Memory) : Prop where
  positive : 0 < (selectPairs raw d).length
  result : Group F C A h (sliceIDs raw d all) (selectPairs raw d) z
  breakpoint :
    let ids := sliceIDs raw d all
    let X := mids C A h ids
    let Y := deltas C A ids
    let r := (GroupSlice.positions raw d).length
    ∃ v k, GroupSlice.Delivered B raw j d C A h all s v ∧
      Edge.ExactRun W GroupSlice.groupSlice s v (GroupSlice.ticks r m) (GroupSlice.writes B r m) ∧
      Trace W B.outW B.outZ B.outIDs F X Y (idTable ids) v z k ∧
      Edge.ExactRun W pipeline s z (GroupSlice.ticks r m+k) (pipelineWrites B F X Y)

variable {lb : LabelMaterial.Bases} {o : GroupSlice.Destinations}
  {sorted tab stop desc bitsN : ℕ} {f : Fin raw.length → ℕ}

/-- The group is determined by the physical producer results and the caller's
group index. No hypothesis about an extracted row or representative is needed. -/
theorem after_order (hj : j < (TileRows.chosen raw).length)
    (order : GroupOrder.Result lb.label sorted tab stop desc bitsN f s)
    (mat : LabelMaterial.Result lb C A h all s) (rep : GroupSlice.Represents raw A all)
    (req : GroupSlice.Request o j s)
    (l : GroupSlice.Layout W (GroupSlice.connect lb sorted desc o) raw.length
      (TileRows.chosen raw).length m raw.length)
    (endpt : GroupSlice.top (GroupSlice.connect lb sorted desc o) raw.length
      (TileRows.chosen raw).length m (GroupSlice.positions raw (TileRows.chosen raw)[j]).length ≤ F)
    (free : s 234 = (F : ℤ)) :
    let B := GroupSlice.connect lb sorted desc o
    let d := (TileRows.chosen raw)[j]
    let ids := sliceIDs raw d all
    let X := mids C A h ids
    let Y := deltas C A ids
    let U := pipelineWindow F X Y (sourceWidth C A h all)
    Runs U pipeline s (pipelineTicks X Y) (pipelineWrites B F X Y)
      (Extracted U B F j raw d C A h all s) := by
  intro B d ids X Y U
  let r := (GroupSlice.positions raw d).length
  have base : Layout B.outW B.outZ B.outIDs F r m := slice_layout l endpt
  have room : F ≤ U.hi := (le_advance F r m).trans (le_advance (advance F r m) r m)
  have layout : GroupSlice.Layout U B raw.length (TileRows.chosen raw).length m r :=
    relocate l (GroupSlice.positions_le raw d) (endpt.trans room)
  have fit : GroupSlice.Fits (U.env 0).width (mids C A h all) (deltas C A all) (idTable all) :=
    source_fits (le_max_right ..)
  have actual : (selectPairs raw d).length ≤ r := (GroupSlice.positions_length raw d).symm.le
  obtain ⟨v, path, done⟩ := GroupSlice.handoff_exact hj (GroupSlice.common_handoff mat order rep)
    mat rep order.slots.sorted.saved.args.dest order.dest req layout actual fit
  have first : Edge.ExactRun U GroupSlice.groupSlice s v (GroupSlice.ticks r m)
      (GroupSlice.writes B r m) := by
    rw [show r = (selectPairs raw d).length from GroupSlice.positions_length ..]
    exact path.toExactRun
  have wide : FitsTable (U.env 0).width (idTable ids) :=
    fun i e => fit.pairs ((GroupSlice.positions raw d).get i) e
  obtain ⟨z, k, full, tr, post⟩ := continue_exact base first (provided done free) le_rfl
    ((width_mono (le_max_left ..)).trans (le_max_left ..))
    ((width_mono (le_max_right ..)).trans (le_max_left ..)) wide
  exact ⟨z, GroupSlice.ticks r m + k, full.steps, Nat.add_le_add_left tr.bound _,
    ⟨done.positive, post, v, k, done, first, tr, full⟩, full.frame, full.writes⟩

#print axioms pipeline
#print axioms pipelineProgram
#print axioms pipeline_size
#print axioms pipeline_clean
#print axioms pipelineWindow
#print axioms sourceWidth
#print axioms source_fits
#print axioms relocate
#print axioms continue_exact
#print axioms after_order

end CVPRelease.DualDedup
