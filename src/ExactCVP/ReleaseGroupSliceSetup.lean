import ExactCVP.ReleaseGroupSliceBoundary

/-! # A concrete caller for a signed end-to-end test -/

namespace CVPRelease.GroupSlice.Integration

open LinftySVP.Algorithm (Memory)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op renaming instruction → opInstruction, eval → evalOp,
  writeAddress → opWrite
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LabelMaterial.Test (addresses rows pairs shift original)

def win : Window := meter 358 16
def dest : Destinations := ⟨334,342,350⟩
def bases : Bases := connect addresses 314 326 dest

/-- The four occurrences of the upstream signed fixture, with a repeated
pair, a diagonal pair and a reversed pair. -/
def raw : List (Twice.Pair 2) :=
  [decode rows (pairs 0), decode rows (pairs 1), decode rows (pairs 2), decode rows (pairs 3)]

theorem represents : Represents raw rows pairs := by
  intro i
  change Fin 4 at i
  fin_cases i <;> rfl

theorem two_groups : (TileRows.chosen raw).length = 2 := by decide
theorem index : 1 < (TileRows.chosen raw).length := by rw [two_groups]; decide

def selected := (TileRows.chosen raw)[1]'index

theorem selected_positions :
    positions raw selected = ([0,2,3] : List (Fin 4)) := by rfl

theorem selected_length : (Twice.selectPairs raw selected).length = 3 := by
  rw [← positions_length, selected_positions]
  rfl

theorem material_layout : LabelMaterial.Layout win addresses 2 4 2 2 :=
  LabelMaterial.consecutive_layout (by decide) (by decide)

theorem sort_layout : GroupOrder.Layout win addresses.label 314 318 322 326 4 2 :=
  ⟨⟨⟨by decide, by decide⟩,
    ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, Or.inl (by decide)⟩,
    Or.inl (by decide), Or.inl (by decide), by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    Or.inl (by decide), Or.inl (by decide), Or.inl (by decide), Or.inl (by decide),
    Or.inl (by decide), Or.inl (by decide), Or.inl (by decide)⟩

theorem slice_layout : Layout win bases 4 (TileRows.chosen raw).length 2 4 := by
  rw [two_groups]
  refine ⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩,⟨by decide,by decide⟩,
    ⟨by decide,by decide⟩,⟨by decide,by decide⟩,⟨by decide,by decide⟩,
    ⟨by decide,by decide⟩,⟨by decide,by decide⟩,?_,?_,?_,?_⟩ <;>
    simp only [Finset.disjoint_left, sources, outputs, Finset.mem_union, mem_rg, bases, connect,
      dest, addresses, LabelMaterial.consecutive] <;> intros <;> omega

theorem across : AcrossOrder addresses 314 318 322 326 4 (TileRows.chosen raw).length 2 := by
  rw [two_groups]
  constructor <;> simp only [Finset.disjoint_left, mem_rg, GroupOrder.mem_writes, addresses,
    LabelMaterial.consecutive] <;> intros <;> omega

/-- The test caller spends eleven real instructions installing pointers,
counts, the bit width and group index. It never installs an ID or slice length. -/
def setupOps : Ops :=
  [.const r[200] 294, .const r[201] 314, .const r[202] 4, .const r[204] 326,
   .const r[206] 2, .const r[207] 318, .const r[208] 322, .const r[209] 1,
   .const r[231] 334, .const r[232] 342, .const r[233] 350]

def setupRegs := rg 200 10 ∪ rg 231 3

variable {s v : Memory}

theorem setup_keeps (mat : LabelMaterial.Result addresses original rows shift pairs s)
    (fr : SameOutside setupRegs s v) :
    LabelMaterial.Result addresses original rows shift pairs v := by
  have reg (a : ℕ) (lo : 210 ≤ a) (hi : a ≤ 230) : a ∉ setupRegs := by
    rw [setupRegs, Finset.mem_union, mem_rg, mem_rg]
    omega
  have free {a k : ℕ} (buf : LabelMaterial.Buffer win a k) : Disjoint (rg a k) setupRegs := by
    refine Finset.disjoint_left.mpr fun i hi => ?_
    have := buf.above hi
    rw [setupRegs, Finset.mem_union, mem_rg, mem_rg]
    omega
  have l := material_layout
  have input := mat.material.input.transport fr (fun a ha he _ _ _ => reg a ha (by omega))
    (free l.rows) (free l.shift) (free l.pairs)
  have old := mat.original
  refine ⟨⟨input, LabelMaterial.keepTable mat.material.plus (free l.dest.left) fr,
    LabelMaterial.keepTable mat.material.minus (free l.dest.right) fr,
    LabelMaterial.keepRow mat.material.label (free l.label) fr⟩,
    ⟨(fr _ (reg _ (by decide) (by decide))).trans old.num,
     (fr _ (reg _ (by decide) (by decide))).trans old.base,
     (fr _ (reg _ (by decide) (by decide))).trans old.target,
     (fr _ (reg _ (by decide) (by decide))).trans old.mid,
     (fr _ (reg _ (by decide) (by decide))).trans old.delta,
     LabelMaterial.keepTable old.data (free l.matrix) fr,
     LabelMaterial.keepRow old.first (free l.target) fr⟩,
    LabelMaterial.keepTable mat.mid (free l.images.left) fr,
    LabelMaterial.keepTable mat.delta (free l.images.right) fr⟩

theorem setup_run (mat : LabelMaterial.Result addresses original rows shift pairs s) :
    Runs win (block setupOps) s 11 setupRegs (fun v =>
      LabelMaterial.Result addresses original rows shift pairs v ∧
      OrderArgs addresses 314 318 322 326 4 2 v ∧ Request dest 1 v) := by
  have safe : safeBlock win setupOps s := by
    simp [setupOps, safeBlock, safeOp, Named.Op.lower, opInstruction, operands, memoryAddresses]
    decide
  have wr : writesIn setupRegs setupOps s := by
    simp [setupOps, writesIn, Named.Op.lower, opWrite, setupRegs, mem_rg]
  have path := Edge.ExactRun.ofBlock setupOps safe wr
  refine path.runs ⟨setup_keeps mat path.frame, ?_, ?_⟩ <;> constructor <;>
    simp [setupOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, addresses,
      LabelMaterial.consecutive, dest]

#print axioms setupOps
#print axioms setup_run
#print axioms selected_positions

end CVPRelease.GroupSlice.Integration
