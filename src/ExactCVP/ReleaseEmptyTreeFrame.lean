import ExactCVP.ReleaseEmptyTreeCode

/-! # Register and arena frames through all peel levels -/

namespace CVPRelease.EmptyTree
open LinftySVP.Algorithm (Memory Program State run run_add bits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP CVP.BinaryFiber CVP.IntegerAveraging
open FlagImage (Stage Local)
open CVPRelease.Flow (Exit Segment)
open Guest (Clean)

open LayerInit (Source)
open RouteKeysRAM (Table)
open LayerJoin (Buffers)

/-- Includes the caller bank and the two scalar copies needed for restart. -/
def Quiet (q : ℕ) : Prop :=
  q < 20 ∨ (74 ≤ q ∧ q < 100) ∨ (120 ≤ q ∧ q < 200) ∨ (222 ≤ q ∧ q < 256)

/-- The caller's low cells untouched even during the reservation. -/
def Bank (q : ℕ) : Prop :=
  Quiet q ∧ q ≠ 226 ∧ q ≠ 227 ∧ q ≠ 228 ∧ q ≠ 229 ∧ q ≠ 230

variable {q j B : ℕ} {b : Source}

theorem caller {q : ℕ} (lo : 140 ≤ q) (hi : q ≤ 159) : Bank q := by
  unfold Bank Quiet
  omega

theorem protected_bank {q : ℕ} (lo : 240 ≤ q) (hi : q < 256) : Bank q := by
  unfold Bank Quiet
  omega

theorem arena_quiet (hi : 257 < b.p) (h : Quiet q) (c t : ℕ) :
    q ∉ LayerInit.arena b c t := by
  unfold Quiet at h
  have first : q ∉ RouteKeysRAM.writes b.table := by
    simp only [RouteKeysRAM.writes,RouteKeysRAM.targets,Finset.mem_union,RouteKeysRAM.mem_regs,
      mem_rg,Source.table,Table.n]
    omega
  have scan : q ∉ LayerJoin.scanArena (b.buffers c t) b.u c t := by
    simp only [LayerJoin.scanArena,Radix.sortWrites,Finset.mem_insert,Radix.mem_writes,
      Slots.mem_writes,Slots.mem_regs,Finset.mem_union,mem_rg,Source.buffers,Source.table]
    omega
  have last : q ∉ LayerJoin.afterWrites b.table (b.buffers c t) c := by
    simp only [LayerJoin.afterWrites,LayerJoin.argRegs,EmitPairs.writes,EmitPairs.mem_regs,
      EmitPairs.mem_outputs,Finset.mem_union,mem_rg,Buffers.emit,Source.buffers,
      Source.table,Table.n]
    omega
  simp only [LayerInit.arena,Finset.mem_union,first,scan,last,LayerInit.mem_writes,or_false]
  simp only [Source.ids,Source.table]
  omega

theorem body_quiet (hi : 257 < b.p) (h : Quiet q) : q ∉ PeelRAM.bodyWrites b := by
  have r := arena_quiet hi h b.u (2*b.u)
  have reg : q ∉ Middle.regs := by rw [Middle.mem_regs]; unfold Quiet at h; omega
  intro hit
  rcases Finset.mem_union.mp hit with call | adv
  · have sub := (Finset.union_subset_union (Finset.Subset.refl (LayerInit.writes b))
      (LayerJoin.middle_subset b.table b.mid)) call
    apply r
    simp only [LayerJoin.middleArena,LayerInit.arena,Finset.mem_union,reg,or_false,
      Source.mid,Source.table,or_assoc] at sub ⊢
    exact sub
  · rw [PeelRAM.mem_advance] at adv
    unfold Quiet at h
    omega

theorem finish_quiet (hi : 257 < b.p) (h : Quiet q) : q ∉ PeelRAM.finishWrites b B := by
  have r := arena_quiet hi h B (4*b.u)
  have reg : q ∉ RootPass.regs := by rw [RootPass.mem_regs]; unfold Quiet at h; omega
  have ne : q ≠ 219 := by unfold Quiet at h; omega
  intro hit
  rcases Finset.mem_union.mp hit with copy | call
  · rw [Finset.mem_singleton] at copy
    unfold Quiet at h
    omega
  have sub := (Finset.union_subset_union (Finset.Subset.refl (LayerInit.writes b))
    (LayerJoin.root_subset b.table (b.top B) B)) call
  apply r
  simp only [LayerJoin.rootArena,LayerInit.arena,Finset.mem_union,reg,or_false,ne,false_or,
    Finset.mem_singleton,Source.top,Source.table,or_assoc] at sub ⊢
  exact sub

theorem loop_quiet (hi : 257 < b.p) (h : Quiet q) : q ∉ PeelRAM.loopWrites b j := by
  induction j generalizing b with
  | zero =>
    rw [PeelRAM.loopWrites,Finset.mem_singleton,show ctl = 256 from rfl]
    unfold Quiet at h
    omega
  | succ j ih =>
    rw [PeelRAM.loopWrites,Finset.mem_union,not_or]
    exact ⟨body_quiet hi h,ih (by rw [PeelRAM.next_ptr]; omega)⟩

theorem peel_quiet (hi : 257 < b.p) (h : Quiet q) : q ∉ PeelRAM.writes b B := by
  have ge : b.p ≤ (PeelRAM.bottom b).p := PeelRAM.descend_ptr b b.j
  rw [PeelRAM.writes,Finset.mem_union,not_or]
  exact ⟨loop_quiet hi h,finish_quiet (hi.trans_le ge) h⟩

variable {a : Args} {x : a.Label} {M : a.Matrix}

def startWrites (a : Args) := Transfers.touched save ∪ MatrixDraw.writes a.draw
def bridgeWrites := Transfers.touched args ∪ (registers ∪ Transfers.touched install)
def prepWrites (a : Args) := startWrites a ∪ bridgeWrites
noncomputable def routeWrites (a : Args) (x : a.Label) :=
  RouteBatch.writes (a.batch x.1) ∪ PeelRAM.writes (a.source x) a.B
noncomputable def treeWrites (a : Args) (x : a.Label) := prepWrites a ∪ routeWrites a x

theorem mem_save : q ∈ Transfers.touched save ↔
    q = 20 ∨ (40 ≤ q ∧ q ≤ 44) ∨ q = 226 ∨ q = 230 := by
  simp [Transfers.touched,Transfers.writes,save,Transfers.dest]
  omega

theorem mem_args : q ∈ Transfers.touched args ↔ q = 20 ∨ q = 228 ∨ q = 227 := by
  simp [Transfers.touched,Transfers.writes,args,Transfers.dest]

theorem mem_install : q ∈ Transfers.touched install ↔
    q = 20 ∨ (100 ≤ q ∧ q ≤ 104) ∨ q = 113 ∨ (117 ≤ q ∧ q ≤ 119) := by
  simp [Transfers.touched,Transfers.writes,install,Transfers.dest]
  omega

theorem mem_restart : q ∈ Transfers.touched restart ↔
    q = 20 ∨ q = 102 ∨ q = 103 ∨ q = 113 := by
  simp [Transfers.touched,Transfers.writes,restart,Transfers.dest]

theorem mem_bridge : q ∈ bridgeWrites ↔
    q = 20 ∨ (100 ≤ q ∧ q ≤ 104) ∨ q = 113 ∨ (117 ≤ q ∧ q ≤ 119) ∨
    q = 219 ∨ q = 228 ∨ q = 227 ∨ q = 229 := by
  simp only [bridgeWrites,Finset.mem_union,mem_args,mem_install,registers,
    Finset.mem_insert,Finset.mem_singleton]
  omega

theorem start_bank (hi : 265 ≤ a.p) (h : Bank q) : q ∉ startWrites a := by
  rw [startWrites,Finset.mem_union,mem_save,MatrixDraw.mem_writes]
  change 265 ≤ a.draw.p at hi
  unfold Bank Quiet at h
  omega

theorem prep_bank (hi : 265 ≤ a.p) (h : Bank q) : q ∉ prepWrites a := by
  rw [prepWrites,Finset.mem_union,not_or,mem_bridge]
  refine ⟨start_bank hi h,?_⟩
  unfold Bank Quiet at h
  omega

theorem prep_high (high : 256 < q) (away : q < a.p ∨ a.draw.next ≤ q) :
    q ∉ prepWrites a := by
  rw [prepWrites,startWrites,Finset.mem_union,Finset.mem_union,mem_save,MatrixDraw.mem_writes,
    mem_bridge]
  change q < a.draw.p ∨ a.draw.next ≤ q at away
  omega

theorem route_quiet (hi : 265 ≤ a.p) (h : Quiet q) : q ∉ routeWrites a x := by
  have p := hi.trans (a.draw_ge.trans a.stop_ge)
  have endPtr := p.trans (a.source_ge x)
  rw [routeWrites,Finset.mem_union,not_or,RouteBatch.mem_writes]
  refine ⟨?_,peel_quiet (by omega) h⟩
  change 265 ≤ (a.batch x.1).p at p
  unfold Quiet at h
  omega

theorem route_fixed (hi : 265 ≤ a.p)
    (h : q = 100 ∨ q = 101 ∨ q = 105 ∨ (116 ≤ q ∧ q < 120)) :
    q ∉ routeWrites a x := by
  have valid := a.valid hi x.1
  have p := valid.high
  rw [routeWrites,Finset.mem_union,not_or,RouteBatch.mem_writes]
  exact ⟨by omega,PeelRAM.writes_fixed (valid.source x.2) valid.free (by
    unfold PeelRAM.fixed
    omega)⟩

theorem route_high (high : 256 < q) (away : q < a.stop ∨ a.next x ≤ q) :
    q ∉ routeWrites a x := by
  have ge := a.source_ge x
  have last : (a.source x).p ≤ a.next x := by
    have lt : (a.source x).p ≤ (PeelRAM.bottom (a.source x)).p := PeelRAM.descend_ptr _ _
    rw [Args.next,PeelRAM.firstFree,LayerInit.Source.root_cells]
    omega
  rw [routeWrites,Finset.mem_union,not_or,RouteBatch.mem_writes]
  refine ⟨?_,fun hit => ?_⟩
  · change q < (a.batch x.1).p ∨ a.next x ≤ q at away
    change (a.batch x.1).free ≤ a.next x at last
    omega
  · have h : (a.source x).p ≤ q ∧ q < a.next x := PeelRAM.writes_high high hit
    omega

theorem tree_bank (hi : 265 ≤ a.p) (h : Bank q) : q ∉ treeWrites a x := by
  rw [treeWrites,Finset.mem_union,not_or]
  exact ⟨prep_bank hi h,route_quiet hi h.1⟩

theorem tree_high (high : 256 < q) (away : q < a.p ∨ a.next x ≤ q) :
    q ∉ treeWrites a x := by
  have := a.draw_ge
  have := a.stop_ge
  have := a.source_ge x
  have le : (a.source x).p ≤ (PeelRAM.bottom (a.source x)).p := PeelRAM.descend_ptr _ _
  have endPtr : (PeelRAM.bottom (a.source x)).p ≤ a.next x := by
    rw [Args.next,PeelRAM.firstFree,LayerInit.Source.root_cells]
    omega
  rw [treeWrites,Finset.mem_union,not_or]
  exact ⟨prep_high high (by omega),route_high high (by omega)⟩

#print axioms peel_quiet
#print axioms tree_bank
#print axioms tree_high
end CVPRelease.EmptyTree
