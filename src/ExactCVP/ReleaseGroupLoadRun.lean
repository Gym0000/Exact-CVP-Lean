import ExactCVP.ReleaseGroupLoadFrame

/-! # Exact execution from just the bank and high arrays -/

namespace CVPRelease.GroupLoad

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt FitsTable)
open Split (IntTable)
open LabelMaterial (Pairs IdsAt idTable mids deltas)
open Spec (Coeff)
open Twice (Pair Cleared keepRows selectPairs)
open TileRows (chosen)
open DualDedup (Before sliceIDs sourceWidth pipelineWindow pipelineWrites pipelineTicks finish advance)
open DedupPayload (dataWidth)

variable {W : Window} {b : Bases} {r g m n u j k i a : ℕ} {s v z : Memory}
  {raw : List (Pair n)} {p : Pairs raw.length u} {A : IntTable u n}
  {C : Cleared m n} {h d : Coeff n} {P : Program} {t q : State}

/-- Exact breakpoint after loading. The pipeline begins in the memory
produced by the fifteen real instructions, with the same high inputs. -/
structure Visit (W : Window) (b : Bases) (j : ℕ) (raw : List (Pair n)) (d : Coeff n)
    (C : Cleared m n) (A : IntTable u n) (h : Coeff n) (p : Pairs raw.length u)
    (s z : Memory) (k : ℕ) : Prop where
  key : ∃ hj : j < (chosen raw).length, (chosen raw)[j] = d
  entry : Entry b j raw C A h p z
  positive : 0 < (selectPairs raw d).length
  group : DualDedup.Group (b.work raw.length m) C A h (sliceIDs raw d p) (selectPairs raw d) z
  path : ExactRun W groupLoad s z k
    (writes b raw.length (mids C A h (sliceIDs raw d p)) (deltas C A (sliceIDs raw d p)))
  bound : k ≤ ticks (mids C A h (sliceIDs raw d p)) (deltas C A (sliceIDs raw d p))
  split :
    let B := b.slice raw.length m
    let F := b.work raw.length m
    let ids := sliceIDs raw d p
    let X := mids C A h ids
    let Y := deltas C A ids
    ∃ v l, k = 15+l ∧ ExactRun W (block loadOps) s v 15 loadRegs ∧
      GroupSlice.Args B raw.length m j v ∧ v 234 = (F : ℤ) ∧
      ExactRun W DualDedup.pipeline v z l (pipelineWrites B F X Y) ∧
      l ≤ pipelineTicks X Y ∧ DualDedup.Extracted W B F j raw d C A h p v z

/-- A general window permits composition with a caller that has already
budgeted space and word widths. These bounds are not input registers. -/
theorem exact_in (a : Entry b j raw C A h p s) (hj : j < (chosen raw).length)
    (endpt : b.next raw.length (GroupSlice.positions raw (chosen raw)[j]).length m ≤ W.hi)
    (wide : sourceWidth C A h p ≤ W.width)
    (hw : DistinctRows.width (GroupSlice.positions raw (chosen raw)[j]).length m
      (dataWidth (mids C A h (sliceIDs raw (chosen raw)[j] p))) ≤ W.width)
    (hz : DistinctRows.width (GroupSlice.positions raw (chosen raw)[j]).length m
      (dataWidth (deltas C A (sliceIDs raw (chosen raw)[j] p))) ≤ W.width) :
    ∃ z k, Visit W b j raw (chosen raw)[j] C A h p s z k := by
  let d := (chosen raw)[j]
  let B := b.slice raw.length m
  let F := b.work raw.length m
  let l := (GroupSlice.positions raw d).length
  have len := GroupSlice.positions_le raw d
  have pos : 0 < raw.length := (a.high.routed j hj).positive.trans_le len
  have room : F ≤ W.hi :=
    (DualDedup.le_advance F l m).trans ((DualDedup.le_advance (advance F l m) l m).trans endpt)
  have space := a.high.space
  obtain ⟨v, load, args, free⟩ := load_exact space hj pos room a.bank
  have high := a.high.keep (v := v) fun i hi _ =>
    load.frame i (fun e => by have := loadRegs_range e; omega)
  have sl := high.routed j hj
  have fit := DualDedup.source_fits wide
  obtain ⟨u₁, first, copied⟩ := GroupSlice.groupSlice_exact (space.layout room) len args
    high.tables sl fit
  have done : GroupSlice.Delivered B raw j d C A h p v u₁ :=
    ⟨GroupSlice.recover copied.toCopied sl.positive high.rep, copied⟩
  obtain ⟨z, k, tail, tr, post⟩ := DualDedup.continue_exact (space.dual len)
    first.toExactRun (DualDedup.provided done free) endpt hw hz
    (fun i e => fit.pairs ((GroupSlice.positions raw d).get i) e)
  have path := DualDedup.append_exact load tail
  have bound := Nat.add_le_add_left tr.bound (GroupSlice.ticks l m)
  exact ⟨z, _, ⟨hj, rfl⟩, a.keep (preserved space len path.frame), done.positive, post,
    path, Nat.add_le_add_left bound 15, v, _, rfl, load, args, free, tail, bound,
    done.positive, post, u₁, k, done, first.toExactRun, tr, tail⟩

/-- The window is a proof parameter computed from the actual signed data.
No bound on scratch or separate length certificate is required. -/
def window (b : Bases) (raw : List (Pair n)) (d : Coeff n) (C : Cleared m n)
    (A : IntTable u n) (h : Coeff n) (p : Pairs raw.length u) :=
  let ids := sliceIDs raw d p
  pipelineWindow (b.work raw.length m) (mids C A h ids) (deltas C A ids) (sourceWidth C A h p)

theorem exact_run (a : Entry b j raw C A h p s) (hj : j < (chosen raw).length) :
    let d := (chosen raw)[j]
    ∃ z k, Visit (window b raw d C A h p) b j raw d C A h p s z k :=
  exact_in a hj le_rfl (le_max_right ..)
    ((DualDedup.width_mono (le_max_left ..)).trans (le_max_left ..))
    ((DualDedup.width_mono (le_max_right ..)).trans (le_max_left ..))

theorem runs (a : Entry b j raw C A h p s) (hj : j < (chosen raw).length) :
    let d := (chosen raw)[j]
    let ids := sliceIDs raw d p
    let X := mids C A h ids
    let Y := deltas C A ids
    let W := window b raw d C A h p
    Runs W groupLoad s (ticks X Y) (writes b raw.length X Y)
      (fun z => ∃ k, Visit W b j raw d C A h p s z k) := by
  obtain ⟨z, k, path⟩ := exact_run a hj
  exact ⟨z, k, path.path.steps, path.bound, ⟨k, path⟩, path.path.frame, path.path.writes⟩

theorem Visit.saved (o : Visit W b j raw d C A h p s z k) :
    let ids := sliceIDs raw d p
    Preserved b raw.length (mids C A h ids) (deltas C A ids) s z :=
  preserved o.entry.high.space (GroupSlice.positions_le ..) o.path.frame

#print axioms window
#print axioms exact_in
#print axioms exact_run
#print axioms runs
#print axioms Visit.saved

end CVPRelease.GroupLoad
