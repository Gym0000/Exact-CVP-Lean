import ExactCVP.ReleaseDualDedupPipeline

/-! # Combined cost, prefix frame, and direct use of producer records -/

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

variable {lb : LabelMaterial.Bases} {o : GroupSlice.Destinations}
  {sorted tab stop desc bitsN : ℕ} {f : Fin raw.length → ℕ}

def pipelineRate (m w z : ℕ) := (16*m+61) + rate m w z

def pipelineTime (r m w z b A : ℕ) :=
  DedupPayload.bitCost r m (max w z) b A (pipelineRate m w z)

theorem pipeline_linear (X Y : IntTable r m) :
    pipelineTicks X Y ≤ (r+1)*pipelineRate m (dataWidth X) (dataWidth Y) := by
  rw [pipelineRate, Nat.mul_add]
  exact Nat.add_le_add (GroupSlice.ticks_le ..) (ticks_le X Y)

theorem pipeline_price (l : Layout x y p F r m) (bound : k ≤ pipelineTicks X Y) (b L : ℕ) :
    (pipelineWindow F X Y b).unit L * k ≤ pipelineTime r m (dataWidth X) (dataWidth Y) b
      (addressBits (max (finish F r m) L)) :=
  DedupPayload.charge_le
    (pass_layout (W := pipelineWindow F X Y b) l.mid l.pairs (le_advance (advance F r m) r m))
    le_rfl (bound.trans (pipeline_linear X Y)) L

/-- In the combined text the three extraction destinations are the only
permitted high writes below F. Both source regions and the caller bank survive. -/
theorem pipeline_frame (l : Layout B.outW B.outZ B.outIDs F r m)
    (fr : SameOutside (pipelineWrites B F X Y) s v) :
    (∀ i, 120 ≤ i → i < 200 → v i = s i) ∧
    (∀ i, 256 < i → i < F → i ∉ GroupSlice.outputs B r m → v i = s i) ∧
    (∀ i, finish F r m ≤ i → v i = s i) := by
  have high := l.high
  have le := le_advance F r m
  have endpt := le_advance (advance F r m) r m
  have out (i : ℕ) (hi : i ∈ GroupSlice.outputs B r m) : 256 < i ∧ i < F := by
    have := l.mid.high
    have := l.delta.high
    have := l.pairs.high
    have := l.mid.bound
    have := l.delta.bound
    have := l.pairs.bound
    simp only [GroupSlice.outputs, Finset.mem_union, mem_rg] at hi
    omega
  have before (i : ℕ) (lt : i < F) (low : i < 200 ∨ 256 < i)
      (miss : i ∉ GroupSlice.outputs B r m) (lo : 120 ≤ i) : v i = s i := by
    have hx : i ∉ touched F X := fun e => lt.not_ge (touched_bounds e).1
    have hy : i ∉ touched (advance F r m) Y := fun e => lt.not_ge (le.trans (touched_bounds e).1)
    exact fr i (by
      simp only [pipelineWrites, Finset.mem_union, GroupSlice.mem_writes, mem_writes,
        miss, hx, hy, or_false]
      omega)
  refine ⟨fun i lo hi => before i (by omega) (.inl hi) (fun e => by have := out i e; omega) lo,
    fun i hi lt miss => before i lt (.inr hi) miss (by omega), ?_⟩
  intro i hi
  unfold finish at hi
  have miss : i ∉ GroupSlice.outputs B r m := fun e => by have := out i e; omega
  have hx : i ∉ touched F X := fun e => (touched_bounds e).2.not_ge (endpt.trans hi)
  have hy : i ∉ touched (advance F r m) Y := fun e => (touched_bounds e).2.not_ge hi
  exact fr i (by
    simp only [pipelineWrites, Finset.mem_union, GroupSlice.mem_writes, mem_writes,
      miss, hx, hy, or_false]
    omega)

structure PipelineReturn (B : GroupSlice.Bases) (F b : ℕ) {r m : ℕ}
    (X Y : IntTable r m) (P : Program) (t z : State) (k : ℕ) : Prop extends
    DistinctRows.Placed (pipelineWindow F X Y b) (t.pc+764) pipeline P t z k
      (pipelineTicks X Y) (pipelineWrites B F X Y) where
  returnPC : z.pc = t.pc+764
  linear : k ≤ (r+1)*pipelineRate m (dataWidth X) (dataWidth Y)
  priced : z.time ≤ t.time + pipelineTime r m (dataWidth X) (dataWidth Y) b
    (addressBits (max (finish F r m) (t.pc+764)))
  saved : ∀ j ≤ k, ∀ v ∈ (run P j t).support,
    (∀ i, 120 ≤ i → i < 200 → v.mem i = t.mem i) ∧
    (∀ i, 256 < i → i < F → i ∉ GroupSlice.outputs B r m → v.mem i = t.mem i) ∧
    (∀ i, finish F r m ≤ i → v.mem i = t.mem i)

/-- Extraction and both passes return at pc+764, leaving the caller instruction
there unexecuted. The price uses the same k as the deterministic PMF. -/
theorem after_order_placed (hj : j < (TileRows.chosen raw).length)
    (order : GroupOrder.Result lb.label sorted tab stop desc bitsN f t.mem)
    (mat : LabelMaterial.Result lb C A h all t.mem) (rep : GroupSlice.Represents raw A all)
    (req : GroupSlice.Request o j t.mem)
    (l : GroupSlice.Layout W (GroupSlice.connect lb sorted desc o) raw.length
      (TileRows.chosen raw).length m raw.length)
    (endpt : GroupSlice.top (GroupSlice.connect lb sorted desc o) raw.length
      (TileRows.chosen raw).length m (GroupSlice.positions raw (TileRows.chosen raw)[j]).length ≤ F)
    (free : t.mem 234 = (F : ℤ)) (live : t.halted = false)
    (code : At P t.pc (pipelineProgram t.pc)) :
    let B := GroupSlice.connect lb sorted desc o
    let d := (TileRows.chosen raw)[j]
    let ids := sliceIDs raw d all
    let X := mids C A h ids
    let Y := deltas C A ids
    let b := sourceWidth C A h all
    ∃ v k, PipelineReturn B F b X Y P t v k ∧
      Extracted (pipelineWindow F X Y b) B F j raw d C A h all t.mem v.mem := by
  obtain ⟨v, k, path, post⟩ := DistinctRows.place_run
    (after_order hj order mat rep req l endpt free) live code (L := t.pc+764) le_rfl
  have layout := slice_layout l endpt
  exact ⟨v, k, ⟨path, path.pc, path.bound.trans (pipeline_linear ..),
    path.time.trans (Nat.add_le_add_left (pipeline_price layout path.bound _ _) _),
    fun j hj q hq => pipeline_frame layout (path.prefixFrame j hj q hq)⟩, post⟩

theorem transfer_ids {N : ℕ} {q : Pairs N u} (Q : ∀ k, Pairs k u → Prop)
    (eq : List.ofFn ids = List.ofFn q) (h : Q r ids) : Q N q := by
  have len := congrArg List.length eq
  rw [List.length_ofFn, List.length_ofFn] at len
  subst N
  have same : ids = q := List.ofFn_injective eq
  exact same ▸ h

/-- A raw list need not be supplied. The source pair words and coefficient
array determine it, and the only group selector is the index in 209. -/
theorem from_records {key : Fin r → ℕ}
    (order : GroupOrder.Result lb.label sorted tab stop desc bitsN key s)
    (mat : LabelMaterial.Result lb C A h ids s) (req : GroupSlice.Request o j s)
    (hj : j < (TileRows.chosen (GroupSlice.records A ids)).length)
    (l : GroupSlice.Layout W (GroupSlice.connect lb sorted desc o) r
      (TileRows.chosen (GroupSlice.records A ids)).length m r)
    (endpt : GroupSlice.top (GroupSlice.connect lb sorted desc o) r
      (TileRows.chosen (GroupSlice.records A ids)).length m r ≤ F)
    (free : s 234 = (F : ℤ)) :
    let B := GroupSlice.connect lb sorted desc o
    let raw := GroupSlice.records A ids
    let d := (TileRows.chosen raw)[j]'hj
    let pairs := (GroupSlice.selectedIDs A ids d).get
    let X := mids C A h pairs
    let Y := deltas C A pairs
    Runs (pipelineWindow F X Y (sourceWidth C A h ids)) pipeline s
      (pipelineTicks X Y) (pipelineWrites B F X Y)
      (Group F C A h pairs (selectPairs raw d)) := by
  have len := GroupSlice.records_length A ids
  generalize eq : GroupSlice.records A ids = raw at len hj l endpt ⊢
  subst r
  have rep := GroupSlice.represents_iff.mpr eq
  let d := (TileRows.chosen raw)[j]
  have room := GroupSlice.positions_le raw d
  have bound : GroupSlice.top (GroupSlice.connect lb sorted desc o) raw.length
      (TileRows.chosen raw).length m (GroupSlice.positions raw d).length ≤ F := by
    have := Nat.mul_le_mul_right m room
    unfold GroupSlice.top at endpt ⊢
    omega
  have path := after_order hj order mat rep req l bound free
  have same : List.ofFn (sliceIDs raw d ids) = List.ofFn (GroupSlice.selectedIDs A ids d).get := by
    rw [sliceIDs, ← List.map_ofFn, List.ofFn_get, List.ofFn_get, GroupSlice.selected_eq rep]
  exact transfer_ids (fun _ q =>
    Runs (pipelineWindow F (mids C A h q) (deltas C A q) (sourceWidth C A h ids)) pipeline s
      (pipelineTicks (mids C A h q) (deltas C A q))
      (pipelineWrites (GroupSlice.connect lb sorted desc o) F (mids C A h q) (deltas C A q))
      (Group F C A h q (selectPairs raw d))) same (path.result (fun _ _ a => a.result))

#print axioms pipelineRate
#print axioms pipelineTime
#print axioms pipeline_linear
#print axioms pipeline_price
#print axioms pipeline_frame
#print axioms after_order_placed
#print axioms transfer_ids
#print axioms from_records

end CVPRelease.DualDedup
