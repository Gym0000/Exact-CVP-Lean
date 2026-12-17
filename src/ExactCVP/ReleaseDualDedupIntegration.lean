import ExactCVP.ReleaseDualDedupOrder
import ExactCVP.ReleaseDualDedupTest

/-! # A single signed run from original coefficients through both deduplications -/

namespace CVPRelease.DualDedup

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Split (IntTable)
open DedupPayload (autoDedup dataWidth autoTicksFor autoRate)
open LabelMaterial (Pairs IdsAt idTable mids deltas)
open Edge (TableAt FitsTable)

namespace Integration

open GroupSlice.Integration (raw selected dest setupOps setupRegs index represents)
open LabelMaterial.Test (addresses original shift pairs entry)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

def win : Window := ⟨258,400,20,by decide⟩
def B := GroupSlice.connect addresses 314 326 dest
def A := LabelMaterial.Test.rows
def selectedPairs : Pairs 3 2 := sliceIDs raw selected pairs
def X := mids original A shift selectedPairs
def Y := deltas original A selectedPairs

theorem material : LabelMaterial.Layout win addresses 2 4 2 2 :=
  LabelMaterial.consecutive_layout (by decide) (by decide)

theorem sort : GroupOrder.Layout win addresses.label 314 318 322 326 4 2 :=
  ⟨⟨⟨by decide, by decide⟩,
    ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, Or.inl (by decide)⟩,
    Or.inl (by decide), Or.inl (by decide), by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    Or.inl (by decide), Or.inl (by decide), Or.inl (by decide), Or.inl (by decide),
    Or.inl (by decide), Or.inl (by decide), Or.inl (by decide)⟩

theorem layout : GroupSlice.Layout win B 4 (TileRows.chosen raw).length 2 4 :=
  relocate GroupSlice.Integration.slice_layout le_rfl (by decide)

/-- One extra instruction pays for the only new argument. -/
def frontier : Ops := [.const r[234] 358]
def caller : Text := .seq LabelMaterial.materialText
  (.seq (block frontier) (.seq (block setupOps) ordered))

def footprint := LabelMaterial.writes addresses 4 2 2 ∪
  ({234} ∪ (setupRegs ∪ (GroupOrder.writes 314 318 322 326 4 (TileRows.chosen raw).length ∪
    pipelineWrites B 358 X Y)))

variable {s v : Memory}

theorem frontier_run (h : LabelMaterial.Result addresses original A shift pairs s) :
    Runs win (block frontier) s 1 {234}
      (fun v => LabelMaterial.Result addresses original A shift pairs v ∧ v 234 = 358) := by
  have safe : safeBlock win frontier s := by
    simp [frontier, safeBlock, safeOp, Named.Op.lower, instruction, operands, memoryAddresses]
    decide
  have wr : writesIn {234} frontier s := by
    simp [frontier, writesIn, Named.Op.lower, writeAddress]
  have path := Edge.ExactRun.ofBlock _ safe wr
  have fr := path.frame
  have sub : ({234} : Finset ℕ) ⊆ LabelMaterial.gatherWrites addresses 4 2 := by decide
  exact path.runs ⟨⟨⟨h.material.input.keep material.toGatherLayout (fr.mono sub),
      LabelMaterial.keepTable h.material.plus (by decide) fr,
      LabelMaterial.keepTable h.material.minus (by decide) fr,
      LabelMaterial.keepRow h.material.label (by decide) fr⟩,
    h.original.gather material (fr.mono sub), LabelMaterial.keepTable h.mid (by decide) fr,
    LabelMaterial.keepTable h.delta (by decide) fr⟩, by
      simp [frontier, evalBlock, Named.Op.lower, eval, Finsupp.update_apply]⟩

theorem setup_run (h : LabelMaterial.Result addresses original A shift pairs s) (ptr : s 234 = 358) :
    Runs win (block setupOps) s 11 setupRegs (fun v =>
      LabelMaterial.Result addresses original A shift pairs v ∧
      GroupSlice.OrderArgs addresses 314 318 322 326 4 2 v ∧
      GroupSlice.Request dest 1 v ∧ v 234 = 358) := by
  have safe : safeBlock win setupOps s := by
    simp [setupOps, safeBlock, safeOp, Named.Op.lower, instruction, operands, memoryAddresses]
    decide
  have wr : writesIn setupRegs setupOps s := by
    simp [setupOps, writesIn, Named.Op.lower, writeAddress, setupRegs, mem_rg]
  have path := Edge.ExactRun.ofBlock setupOps safe wr
  refine path.runs ⟨GroupSlice.Integration.setup_keeps h path.frame, ?_, ?_,
    (path.frame _ (by decide)).trans ptr⟩ <;> constructor <;>
    simp [setupOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, addresses,
      LabelMaterial.consecutive, dest]

theorem sizes : dataWidth X = 4 ∧ dataWidth Y = 5 ∧ kept X = [2] ∧ kept Y = [1,2] := by
  decide

def Check (z : Memory) : Prop :=
  z 235 = 1 ∧ z 22 = 2 ∧ z 234 = 400 ∧
  WordsAt z 364 [2] ∧ WordsAt z 367 [14,-8] ∧ WordsAt z 373 [1,0] ∧
  WordsAt z 385 [1,2] ∧ WordsAt z 388 [4,-18,-4,18] ∧ WordsAt z 394 [0,1,1,0]

theorem read_back (o : Result 358 X Y (idTable selectedPairs) v) : Check v := by
  have wc := o.w.count
  have zc := o.z.count
  obtain ⟨wp, wx, wi⟩ := o.mid.words
  obtain ⟨zp, zx, zi⟩ := o.delta.words
  rw [sizes.2.2.1] at wc wp wx wi
  rw [sizes.2.2.2] at zc zp zx zi
  exact ⟨wc, zc, o.next, wp, wx, wi, zp, zx, zi⟩

theorem suffix (mat : LabelMaterial.Result addresses original A shift pairs s)
    (args : GroupSlice.OrderArgs addresses 314 318 322 326 4 2 s)
    (req : GroupSlice.Request dest 1 s) (ptr : s 234 = 358) :
    Runs win ordered s (GroupOrder.ticks 4 2 + pipelineTicks X Y)
      (GroupOrder.writes 314 318 322 326 4 (TileRows.chosen raw).length ∪ pipelineWrites B 358 X Y)
      (fun z => Check z ∧ Group 358 original A shift selectedPairs (Twice.selectPairs raw selected) z) := by
  have path := order_then_pipeline (F := 358) index sort args mat represents req
    GroupSlice.Integration.across layout ptr (by decide) (by decide) (by decide)
    (by decide) (by decide)
  apply path.result
  rintro z _ ⟨v, _, out⟩
  exact ⟨read_back out.result.physical, out.result⟩

/-- The second of two descriptors selects raw positions 0, 2 and 3. The
opposite orientation creates two different signed difference rows but one
midpoint. No materialized row, order, width, or selected count is installed. -/
theorem signed_run (s : Memory) :
    Runs win caller (entry s) 8424 footprint
      (fun z => Check z ∧ Group 358 original A shift selectedPairs (Twice.selectPairs raw selected) z) := by
  have cap : LabelMaterial.ticks 4 2 2 + (1 + (11 + (GroupOrder.ticks 4 2 + pipelineTicks X Y))) =
      8424 := by decide
  rw [← cap, caller, footprint]
  obtain ⟨_, first, result⟩ := LabelMaterial.material_exact material (LabelMaterial.Test.data s)
    LabelMaterial.Test.bounds (by decide)
  apply (first.runs (post := LabelMaterial.Result addresses original A shift pairs) result).seq
  intro _ _ mat
  apply (frontier_run mat).seq
  rintro _ _ ⟨mat', ptr⟩
  apply (setup_run mat' ptr).seq
  rintro _ _ ⟨mat'', args, req, free⟩
  exact suffix mat'' args req free

end Integration

#print axioms Integration.frontier
#print axioms Integration.caller
#print axioms Integration.material
#print axioms Integration.sort
#print axioms Integration.layout
#print axioms Integration.frontier_run
#print axioms Integration.setup_run
#print axioms Integration.sizes
#print axioms Integration.read_back
#print axioms Integration.suffix
#print axioms Integration.signed_run

end CVPRelease.DualDedup
