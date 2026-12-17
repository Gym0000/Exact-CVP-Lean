import ExactCVP.ReleaseTabAllocateAppend

/-! The forest descriptor reader and the nested peel and emit programs
also preserve the durable bank. This is a property of their actual write
sets, independent of any prior contents. -/

namespace CVPRelease.TabAllocate

open LinftySVP.Algorithm (Memory Program State run addressBits bits)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (TableAt RowAt ExactRun)
open TableRows (distinct select score margin)
open TabSelect (Scalars Buffers Represents answer dataWidth digits)

open LayerInit (Source)
open RouteKeysRAM (Table)
open AppendRoots.Forest (Tree)

variable {src : Source} {B q l base j : ℕ}

theorem arena_bank (hp : 256 < src.p) (lo : 140 ≤ q) (up : q ≤ 199) (c t : ℕ) :
    q ∉ LayerInit.arena src c t := by
  have init : q ∉ LayerInit.writes src := by
    simp only [LayerInit.mem_writes, Source.ids, Source.table]
    omega
  have keys : q ∉ RouteKeysRAM.writes src.table := by
    simp only [RouteKeysRAM.writes, RouteKeysRAM.targets, Finset.mem_union, RouteKeysRAM.mem_regs,
      mem_rg, Source.table]
    omega
  have scan : q ∉ LayerJoin.scanArena (src.buffers c t) src.u c t := by
    simp only [LayerJoin.scanArena, Radix.sortWrites, Finset.mem_insert, Radix.mem_writes,
      Slots.mem_writes, Slots.mem_regs, Finset.mem_union, mem_rg, Source.buffers, Source.table]
    omega
  have emit : q ∉ LayerJoin.afterWrites src.table (src.buffers c t) c := by
    simp only [LayerJoin.afterWrites, LayerJoin.argRegs, EmitPairs.writes, EmitPairs.mem_regs,
      EmitPairs.mem_outputs, Finset.mem_union, mem_rg, LayerJoin.Buffers.emit, Source.buffers,
      Source.table]
    omega
  simp only [LayerInit.arena, Finset.mem_union, not_or]
  exact ⟨⟨init, keys, scan⟩, emit⟩

theorem middle_bank (hp : 256 < src.p) (lo : 140 ≤ q) (up : q ≤ 199) :
    q ∉ PeelRAM.bodyWrites src := by
  intro hit
  rcases Finset.mem_union.mp hit with call | move
  · have big := (Finset.union_subset_union (Finset.Subset.refl (LayerInit.writes src))
      (LayerJoin.middle_subset src.table src.mid)) call
    have free := arena_bank hp lo up src.u (2*src.u)
    have miss : q ∉ Middle.regs := by rw [Middle.mem_regs]; omega
    simp only [LayerJoin.middleArena, LayerInit.arena, Finset.mem_union, miss,
      or_false, Source.mid, Source.table, or_assoc] at big free
    exact free big
  · rw [PeelRAM.mem_advance] at move
    omega

theorem finish_bank (hp : 256 < src.p) (lo : 140 ≤ q) (up : q ≤ 199) :
    q ∉ PeelRAM.finishWrites src B := by
  intro hit
  rcases Finset.mem_union.mp hit with quota | call
  · rw [Finset.mem_singleton] at quota
    omega
  have big := (Finset.union_subset_union (Finset.Subset.refl (LayerInit.writes src))
    (LayerJoin.root_subset src.table (src.top B) B)) call
  have free := arena_bank hp lo up B (4*src.u)
  have miss : q ∉ RootPass.regs := by rw [RootPass.mem_regs]; omega
  have ne : q ≠ 219 := by omega
  simp only [LayerJoin.rootArena, LayerInit.arena, Finset.mem_union, miss, Finset.mem_singleton,
    ne, false_or, or_false, Source.top, Source.table, or_assoc] at big free
  exact free big

theorem peel_loop_bank (hp : 256 < src.p) (lo : 140 ≤ q) (up : q ≤ 199) :
    q ∉ PeelRAM.loopWrites src j := by
  induction j generalizing src with
  | zero =>
    rw [PeelRAM.loopWrites, Finset.mem_singleton, show ctl = 256 from rfl]
    omega
  | succ j ih =>
    rw [PeelRAM.loopWrites, Finset.mem_union, not_or]
    exact ⟨middle_bank hp lo up, ih (by rw [PeelRAM.next_ptr]; omega)⟩

theorem peel_bank (hp : 256 < src.p) (lo : 140 ≤ q) (up : q ≤ 199) :
    q ∉ PeelRAM.writes src B := by
  rw [PeelRAM.writes, Finset.mem_union, not_or]
  exact ⟨peel_loop_bank hp lo up, finish_bank (hp.trans_le (PeelRAM.descend_ptr ..)) lo up⟩

theorem forest_bank {floor : ℕ} {xs : List (Coeff l)} {ts : List (Tree l)}
    (layout : AppendRoots.Forest.Layout floor base xs ts)
    (hb : 265 ≤ base) (q : ℕ) (lo : 140 ≤ q) (up : q ≤ 199) :
    q ∉ AppendRoots.Forest.touched base ts xs.length := by
  induction ts generalizing xs with
  | nil =>
    rw [AppendRoots.Forest.touched, Finset.mem_singleton, show ctl = 256 from rfl]
    omega
  | cons t ts ih =>
    have tail := ih layout.tail
    rw [List.length_append] at tail
    have region := layout.regions t List.mem_cons_self
    rw [AppendRoots.Forest.touched, Finset.mem_union, not_or]
    refine ⟨?_, tail⟩
    rw [Tree.changes, Finset.mem_union, Finset.mem_union, not_or, not_or]
    refine ⟨fun hit => by have := AppendRoots.Forest.prep_low hit; omega,
      peel_bank region.valid.high lo up, ?_⟩
    rw [AppendRoots.mem_writes]
    omega

#print axioms arena_bank
#print axioms peel_bank
#print axioms forest_bank

end CVPRelease.TabAllocate
