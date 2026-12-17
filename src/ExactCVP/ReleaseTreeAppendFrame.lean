import ExactCVP.ReleaseTreeEdge
import ExactCVP.ReleaseAppendRoots
import ExactCVP.ReleaseForestArgs
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseFlagStage

/-! # The caller's bank across every middle iteration and the final scan -/

namespace CVPRelease.TreeAppend

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open CVPRelease.Flow (Segment Exit)
open LeafBatch (Job Row Route)
open FlagImage (Stage)
open CVP.IntegerAveraging (Vec)
open TreeEdge (Args floorAddr)
open AppendRoots (cursor Controller)

variable {d r D c : ℕ} {J : Job d r D c} {a : Args} {P : Program} {s z : State}

open LayerInit (Source)
open PeelRAM (loopWrites bodyWrites finishWrites)
variable {u : Source} {q j B t : ℕ}

theorem arena_away (hi : 256 < u.p) (lo : 120 ≤ q) (top : q < 200) :
    q ∉ LayerInit.arena u B t := by
  have first : q ∉ RouteKeysRAM.writes u.table := by
    simp only [RouteKeysRAM.writes,RouteKeysRAM.targets,Finset.mem_union,RouteKeysRAM.mem_regs,
      mem_rg,Source.table]
    omega
  have scan : q ∉ LayerJoin.scanArena (u.buffers B t) u.u B t := by
    simp only [LayerJoin.scanArena,Radix.sortWrites,Finset.mem_insert,Radix.mem_writes,
      Slots.mem_writes,Slots.mem_regs,Finset.mem_union,mem_rg,Source.buffers,Source.table]
    omega
  have last : q ∉ LayerJoin.afterWrites u.table (u.buffers B t) B := by
    simp only [LayerJoin.afterWrites,LayerJoin.argRegs,EmitPairs.writes,EmitPairs.mem_regs,
      EmitPairs.mem_outputs,Finset.mem_union,mem_rg,LayerJoin.Buffers.emit,Source.buffers,Source.table]
    omega
  have init : q ∉ LayerInit.writes u := by
    rw [LayerInit.mem_writes,Source.ids,Source.table]
    simp only
    omega
  simp only [LayerInit.arena,Finset.mem_union,first,scan,last,init,or_false,not_false_eq_true]

theorem middle_away (hi : 256 < u.p) (lo : 120 ≤ q) (top : q < 200) :
    q ∉ bodyWrites u := by
  have small : q ∉ Middle.regs := by rw [Middle.mem_regs]; omega
  have h := arena_away (B := u.u) (t := 2*u.u) hi lo top
  intro hit
  rcases Finset.mem_union.mp hit with step | adv
  · have member := (Finset.union_subset_union (Finset.Subset.refl (LayerInit.writes u))
      (LayerJoin.middle_subset u.table u.mid)) step
    apply h
    simp only [LayerJoin.middleArena,LayerInit.arena,Finset.mem_union,small,or_false,
      Source.mid,Source.table,or_assoc] at member ⊢
    exact member
  · rw [PeelRAM.mem_advance] at adv
    omega

theorem root_away (hi : 256 < u.p) (lo : 120 ≤ q) (top : q < 200) :
    q ∉ finishWrites u B := by
  have small : q ∉ RootPass.regs := by rw [RootPass.mem_regs]; omega
  have ne : q ≠ 219 := by omega
  intro hit
  rcases Finset.mem_union.mp hit with save | step
  · rw [Finset.mem_singleton] at save
    omega
  · have member := (Finset.union_subset_union (Finset.Subset.refl (LayerInit.writes u))
      (LayerJoin.root_subset u.table (u.top B) B)) step
    apply arena_away (B := B) (t := 4*u.u) hi lo top
    simp only [LayerJoin.rootArena,LayerInit.arena,Finset.mem_union,small,or_false,
      ne,false_or,Finset.mem_singleton,Source.top,Source.table,or_assoc] at member ⊢
    exact member

theorem loop_away (hi : 256 < u.p) (lo : 120 ≤ q) (top : q < 200) :
    q ∉ loopWrites u j := by
  induction j generalizing u with
  | zero =>
    rw [loopWrites,Finset.mem_singleton,show ctl = 256 from rfl]
    omega
  | succ j ih =>
    rw [loopWrites,Finset.mem_union,not_or]
    exact ⟨middle_away hi lo top,ih (by rw [PeelRAM.next_ptr]; omega)⟩

theorem peel_away (hi : 256 < u.p) (lo : 120 ≤ q) (top : q < 200) :
    q ∉ PeelRAM.writes u B :=
  fun hit => (Finset.mem_union.mp hit).elim (loop_away hi lo top)
    (root_away (hi.trans_le (PeelRAM.descend_ptr u u.j)) lo top)

theorem online_away {b : RouteBatch.Batch} (h : RouteBatch.Valid b) (tape : b.Tape)
    (lo : 120 ≤ q) (top : q < 200) : q ∉ TreeEdge.onlineWrites b tape := by
  have := h.high
  rw [TreeEdge.onlineWrites,Finset.mem_union,RouteBatch.mem_writes]
  exact not_or.mpr ⟨by omega,peel_away ((show 256 < 258 by decide).trans_le h.free) lo top⟩

/-- This frame removes the caller bank even from the online phase. -/
def edgeWrites (J : Job d r D c) (endPtr : ℕ) :=
  TreeEdge.writes J endPtr \ rg 120 80

theorem edge_route {y : Exit (TreeEdge.Sample (15*d+r))} (h : J.Layout)
    (p : TreeEdge.Branch J a P s y) :
    Route P J.pc (J.pc+1608) (edgeWrites J (y.state.mem 115).toNat) s y.state y.ticks := by
  cases p with
  | @done x v out final dur hist _ l site call tape =>
    let endPtr := ((final tape).mem 115).toNat
    have producer : TreeEdge.markWrites J 0 J.k ⊆ edgeWrites J endPtr := by
      intro i hit
      have off := (Finset.mem_sdiff.mp hit).2
      rw [mem_rg] at off
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hit,by rw [mem_rg]; omega⟩
    have adapter : TreeEdge.regs ⊆ edgeWrites J endPtr := by
      intro i hit
      rw [TreeEdge.mem_regs] at hit
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))),by rw [mem_rg]; omega⟩
    have online : TreeEdge.onlineWrites (TreeEdge.batch J a x.value) tape ⊆
        edgeWrites J endPtr := by
      intro i hit
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ ?_,?_⟩
      · by_cases hi : 256 < i
        · have lo : J.stop ≤ i ∧ i < endPtr := by
            unfold endPtr
            rw [(call.peel tape).free,Int.toNat_natCast]
            exact TreeEdge.online_high tape hi hit
          exact Finset.mem_union_right _ (mem_rg.mpr ⟨lo.1,by omega⟩)
        exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
      · rw [mem_rg]
        exact fun eq => online_away l.valid tape eq.1 eq.2 hit
    have mid := (hist.result h).pc
    have pc := l.pc
    have route := (TreeEdge.online_route l.valid l.input l.paid.live site call tape).1
    exact ((TreeEdge.producer_route h hist).mono le_rfl (by omega : J.pc+565 ≤ J.pc+1608)
      producer).seq (((Route.charged l.paid).mono (by omega) (by omega) adapter).seq
        (route.mono (by omega) (by omega) online))

theorem edge_bank {y : Exit (TreeEdge.Sample (15*d+r))} (h : J.Layout)
    (p : TreeEdge.Branch J a P s y) (lo : 120 ≤ q) (top : q < 200) :
    y.state.mem q = s.mem q :=
  TreeEdge.route_frame (edge_route h p) q
    (fun hit => (Finset.mem_sdiff.mp hit).2 (mem_rg.mpr ⟨lo,top⟩))

#print axioms loop_away
#print axioms peel_away
#print axioms edge_route
#print axioms edge_bank
end CVPRelease.TreeAppend
