import ExactCVP.ReleaseLayerInitRoot

/-!
# The caller's high memory frame

Every high cell outside the half-open allocation survives every clock
of the combined program, even if it belongs to another retained level.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image, run → execute

namespace CVPRelease.LayerInit
open LayerJoin (Buffers)
open RouteKeysRAM (Table)

def arena (a : Source) (c t : ℕ) :=
  writes a ∪ (RouteKeysRAM.writes a.table ∪
    LayerJoin.scanArena (a.buffers c t) a.u c t) ∪
    LayerJoin.afterWrites a.table (a.buffers c t) c

variable {a : Source} {c t B q j k : ℕ} {P : Image} {s w z y : CPU}

/-- The capacity frame has no gaps and contains no extra high cell. -/
theorem arena_high (high : 256 < q) :
    q ∈ arena a c t ↔ a.p ≤ q ∧ q < a.stop c t := by
  have first : q ∈ RouteKeysRAM.writes a.table ↔ a.p ≤ q ∧ q < a.ids := by
    simp only [RouteKeysRAM.writes,RouteKeysRAM.targets,Finset.mem_union,RouteKeysRAM.mem_regs,
      mem_rg,Source.ids,Source.table,Source.n,Table.n]
    omega
  have scan : q ∈ LayerJoin.scanArena (a.buffers c t) a.u c t ↔
      a.ids ≤ q ∧ q < (a.buffers c t).newX := by
    simp only [LayerJoin.scanArena,Radix.sortWrites,Finset.mem_insert,Radix.mem_writes,
      Slots.mem_writes,Slots.mem_regs,Finset.mem_union,mem_rg,Source.buffers,Source.ids]
    omega
  have last : q ∈ LayerJoin.afterWrites a.table (a.buffers c t) c ↔
      (a.buffers c t).newX ≤ q ∧ q < a.stop c t := by
    simp only [LayerJoin.afterWrites,LayerJoin.argRegs,EmitPairs.writes,EmitPairs.mem_regs,
      EmitPairs.mem_outputs,Finset.mem_union,mem_rg,Buffers.emit,Source.stop,Source.buffers,
      Source.table,Source.n,Table.n]
    omega
  simp only [arena,Finset.mem_union,first,scan,last,mem_writes]
  simp only [Source.stop,Source.buffers,Source.ids,Source.table]
  omega

theorem middle_arena (high : 256 < q) :
    q ∈ writes a ∪ LayerJoin.middleArena a.table a.mid ↔ a.p ≤ q ∧ q < a.midWindow.hi := by
  rw [← show a.stop a.u (2*a.u) = a.midWindow.hi from rfl,← arena_high high]
  have notReg : q ∉ Middle.regs := by rw [Middle.mem_regs]; omega
  simp only [LayerJoin.middleArena,arena,Finset.mem_union,notReg,or_false,Source.mid,Source.table]
  simp only [or_assoc]

theorem root_arena (high : 256 < q) :
    q ∈ writes a ∪ LayerJoin.rootArena a.table (a.top B) B ↔
      a.p ≤ q ∧ q < (a.topWindow B).hi := by
  rw [← show a.stop B (4*a.u) = (a.topWindow B).hi from rfl,← arena_high high]
  have notReg : q ∉ RootPass.regs := by rw [RootPass.mem_regs]; omega
  have ne : q ≠ 219 := by omega
  simp only [LayerJoin.rootArena,arena,Finset.mem_union,notReg,or_false,ne,false_or,Finset.mem_singleton,
    Source.top,Source.table]
  simp only [or_assoc]

theorem middle_high_frame (l : MiddleLinked P s a w z k) (hj : j ≤ ticks a.u+k)
    (hy : y ∈ (execute P j s).support) (high : 256 < q)
    (outside : q < a.p ∨ a.midWindow.hi ≤ q) : y.mem q = s.mem q := by
  have sub := Finset.union_subset_union (Finset.Subset.refl (writes a))
    (LayerJoin.middle_subset a.table a.mid)
  exact ((l.saved j hj y hy).1.mono sub) q (by rw [middle_arena high]; omega)

theorem root_high_frame (l : RootLinked P s a B w z k) (hj : j ≤ ticks a.u+k)
    (hy : y ∈ (execute P j s).support) (high : 256 < q)
    (outside : q < a.p ∨ (a.topWindow B).hi ≤ q) : y.mem q = s.mem q := by
  have sub := Finset.union_subset_union (Finset.Subset.refl (writes a))
    (LayerJoin.root_subset a.table (a.top B) B)
  exact ((l.saved j hj y hy).1.mono sub) q (by rw [root_arena high]; omega)

end CVPRelease.LayerInit
