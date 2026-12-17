import ExactCVP.ReleaseGroupSliceSetup

/-! # Signed extraction from an actual materialization and stable sort -/

namespace CVPRelease.GroupSlice.Integration

open LinftySVP.Algorithm (Memory)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LabelMaterial.Test (addresses rows pairs shift original entry)
open DistinctRows (Materialized)

def caller : Text :=
  .seq LabelMaterial.materialText (.seq (block setupOps) (.seq GroupOrder.groupOrder groupSlice))

def footprint :=
  LabelMaterial.writes addresses 4 2 2 ∪
    (setupRegs ∪ (GroupOrder.writes 314 318 322 326 4 2 ∪ writes bases 3 2))

theorem caller_clean : RSA.Machine.Primitives.coinFree (lowered caller) = true := rfl

def Check (z : Memory) : Prop :=
  z 22 = 3 ∧ z 216 = 1 ∧ z 204 = 326 ∧
  WordsAt z 314 [1,0,2,3] ∧ WordsAt z 326 [0,1,1,3] ∧
  WordsAt z 334 [14,-8,14,-8,14,-8] ∧
  WordsAt z 342 [4,-18,4,-18,-4,18] ∧
  WordsAt z 350 [0,1,0,1,1,0]

theorem sorted_ids : Radix.passes (packed rows pairs) (List.finRange 4) 2 = [1,0,2,3] := by
  decide

theorem physical_pairs : GroupOrder.descriptors (packed rows pairs) = [(0,1),(1,3)] := by
  decide

theorem read_back {v z : Memory}
    (order : GroupOrder.Result addresses.label 314 318 322 326 2 (packed rows pairs) v)
    (done : Delivered bases raw 1 selected original rows shift pairs v z) : Check z := by
  obtain ⟨_, sorted, desc⟩ := order.words
  rw [sorted_ids] at sorted
  rw [physical_pairs] at desc
  have stream : WordsAt v 314 [1,0,2,3] := sorted
  have pairsAt : WordsAt v 326 [0,1,1,3] := desc
  have start : offset bases 1 v = 1 := by
    have x : v 328 = 1 := pairsAt ⟨2, by decide⟩
    change (v 328).toNat = 1
    rw [x]
    rfl
  have left := done.physical.mid
  have right := done.physical.delta
  have ids := done.pairs
  rw [selected_positions] at left right ids
  change Materialized z 334 (([0,2,3] : List (Fin 4)).map
    (LabelMaterial.mids original rows shift pairs)) at left
  change Materialized z 342 (([0,2,3] : List (Fin 4)).map
    (LabelMaterial.deltas original rows pairs)) at right
  change Materialized z 350 (([0,2,3] : List (Fin 4)).map (LabelMaterial.idTable pairs)) at ids
  rw [LabelMaterial.Test.mid_values] at left
  rw [LabelMaterial.Test.delta_values] at right
  have kept (i : ℕ) (hi : 314 ≤ i ∧ i < 318 ∨ 326 ≤ i ∧ i < 330) : z i = v i := by
    apply done.physical.saved.inputs
    rw [two_groups]
    simp only [sources, Finset.mem_union, mem_rg, bases, connect, raw, List.length_cons,
      List.length_nil]
    omega
  refine ⟨by rw [done.count, selected_length]; rfl, by rw [done.physical.start, start]; rfl,
    done.physical.args.desc, ?_, ?_, left.words, right.words, ids.words⟩
  · intro i
    have hi : i.val < 4 := i.isLt
    exact (kept _ (by omega)).trans (stream i)
  · intro i
    have hi : i.val < 4 := i.isLt
    exact (kept _ (by omega)).trans (pairsAt i)

theorem suffix {s : Memory} (mat : LabelMaterial.Result addresses original rows shift pairs s)
    (args : OrderArgs addresses 314 318 322 326 4 2 s) (req : Request dest 1 s) :
    Runs win (.seq GroupOrder.groupOrder groupSlice) s 1174
      (GroupOrder.writes 314 318 322 326 4 2 ∪ writes bases 3 2) Check := by
  have path := order_then_slice index sort_layout args mat represents req across slice_layout
    LabelMaterial.Test.bounds (by decide)
  dsimp only at path
  have len : (Twice.selectPairs raw ((TileRows.chosen raw)[1]'index)).length = 3 := selected_length
  have groups := two_groups
  have orderTime : GroupOrder.ticks raw.length 2 = 857 := by decide
  have cost : ticks 3 2 = 317 := by decide
  rw [len, orderTime, cost] at path
  have groupWrites : GroupOrder.writes 314 318 322 326 raw.length (TileRows.chosen raw).length =
      GroupOrder.writes 314 318 322 326 4 2 := by rw [groups]; rfl
  rw [groupWrites] at path
  apply path.result
  rintro z _ ⟨v, order, _, _, post⟩
  exact read_back order post

/-- From the existing fixture's original input on arbitrary background
memory, run both material passes, the eleven caller instructions, the
existing group producer and the new extraction. The chosen group is the
second descriptor, and the phase costs are 1078, 11, at most 857 and 317. -/
theorem signed_run (s : Memory) :
    Runs win caller (entry s) 2263 footprint Check := by
  obtain ⟨_, first, mat⟩ := LabelMaterial.material_exact material_layout (LabelMaterial.Test.data s)
    LabelMaterial.Test.bounds (by decide)
  have start := first.runs (post := LabelMaterial.Result addresses original rows shift pairs) mat
  have cost : LabelMaterial.ticks 4 2 2 + (11 + 1174) = 2263 := by decide
  rw [← cost, caller, footprint]
  apply start.seq
  intro t _ result
  apply (setup_run result).seq
  rintro v _ ⟨h, a, q⟩
  exact suffix h a q

#print axioms caller
#print axioms caller_clean
#print axioms read_back
#print axioms signed_run

end CVPRelease.GroupSlice.Integration
