import ExactCVP.ReleaseTreeAppendFixture

/-! # Empty prior list, zero-stride credit and a depth-one zero-cap run -/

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

namespace Tests
open LinftySVP.Algorithm (init)
open EndLeaf.Boundary (host three)
open LeafBatch.Boundary (rankZero)
open RouteBatch.Tests (rootTape deepTape)
open TreeEdge (packed)
open TreeEdge.Tests (root_paths cross)

def first : Args := ⟨0,260,1,0,257,1⟩

theorem three_valid (a : Args) (hi : 256 < a.mat) (k pc : ℕ) :
    (packed three a k 1 2 pc).Valid := by
  have b := LeafBatch.Boundary.three_valid k pc
  exact TreeEdge.packed_valid three hi k 1 2 pc b.positive b.original b.small b.fields

/-- Positive dimension, no arrivals, no old rows. The entire reserved
slot, even when dirty, survives the real zero-copy collector. -/
theorem zero_count (old : Memory) (tail : Program) :
    let J := packed three first 0 1 2 9
    ∃ m, TreeEdge.Input J first m ∧ Reserve J first [] 0 m ∧
      let s := {init m with pc := 9, time := 11, peak := 1}
      ∃ k z, z ∈ (run (host 9 program tail) k s).support ∧ z.pc = 1646 ∧ z.halted = false ∧
        z.mem 103 = 0 ∧ z.mem 116 = 1 ∧ z.mem 117 = 0 ∧ z.mem 118 = 257 ∧ z.mem 119 = 0 ∧
        z.mem 212 = 0 ∧ z.mem 113 = z.mem 115 ∧ Guest.Clean (z.mem 113).toNat z.mem ∧
        ∀ i, 257 ≤ i → i < 260 → z.mem i = old i := by
  intro J
  obtain ⟨m,i,res,_,dirty,μ,e,ends⟩ := fixture (xs := []) (left := 0)
    three 0 1 2 9 old 11 1 tail (by decide : 256 < first.acc) rfl rfl (by decide)
    (three_valid first (by decide) 0 9)
  obtain ⟨x,hx,phys,eq⟩ := e.realize [] rfl (fun _ => false)
  have out := ends x hx
  have none : x.value = [] := eq
  have lo : 260 ≤ floorAddr J := (TreeEdge.packed_layout three
    (by decide : 256 < first.mat) 0 1 2 9).2.below
  refine ⟨m,i,res,x.ticks,x.state,phys,out.pc,out.live,out.next.arrivals,out.next.cap,
    by rw [out.controller.stored,none]; rfl,out.controller.ptr,out.controller.remaining,
    by rw [out.count,none]; rfl,out.next.ptr,out.clean,?_⟩
  intro j hj top
  exact (out.kept.other _ (by omega) (by rw [none]; exact hj)
    (top.trans_le lo)).trans (dirty _ hj top)

private theorem empty_row {rows : List (Vec 0)} (len : rows.length = 3) :
    rows = [fun _ => 0,fun _ => 0,fun _ => 0] := by
  apply List.ext_getElem
  · exact len
  · intro j _ _
    exact funext fun l => Fin.elim0 l

/-- One genuine logical root changes 117 even though it has zero words. -/
theorem zero_stride (old : Memory) (tail : Program) :
    let J := packed rankZero first 3 0 0 19
    ∃ m, TreeEdge.Input J first m ∧ Reserve J first [] 0 m ∧
      let s := {init m with pc := 19, time := 31, peak := 0}
      ∃ k z, z ∈ (run (host 19 program tail) k s).support ∧ z.pc = 1656 ∧ z.halted = false ∧
        z.mem 103 = 3 ∧ z.mem 117 = 1 ∧ z.mem 119 = 0 ∧ z.mem 212 = 1 ∧
        (AppendRoots.readback 0 z.mem).length = 1 ∧ z.mem 257 = old 257 := by
  intro J
  have b := LeafBatch.Boundary.zero_valid 3 19
  have valid : J.Valid := TreeEdge.packed_valid rankZero (by decide : 256 < first.mat) 3 0 0 19
    b.positive b.original b.small b.fields
  obtain ⟨m,i,res,_,dirty,μ,e,ends⟩ := fixture (xs := []) (left := 0)
    rankZero 3 0 0 19 old 31 0 tail (by decide : 256 < first.acc) rfl rfl (by decide) valid
  obtain ⟨x,hx,phys,eq⟩ := e.realize (List.replicate 3 (fun _ => false)) rfl rootTape
  have out := ends x hx
  have one : x.value.length = 1 := by
    have hit (rows : List (Vec 0)) (len : rows.length = 3) :
        (SplitPaths.collect rankZero.M 0 1 rows
          (SplitPaths.paths (Front.groupBits 0) 0 3 rootTape)).length = 1 := by
      rw [empty_row len,root_paths]
      decide
    rw [eq]
    exact hit _ (by rw [List.length_map,List.length_replicate])
  have lo : 260 ≤ floorAddr J := (TreeEdge.packed_layout rankZero
    (by decide : 256 < first.mat) 3 0 0 19).2.below
  exact ⟨m,i,res,x.ticks,x.state,phys,out.pc,out.live,out.next.arrivals,
    by rw [out.controller.stored,List.nil_append,one]; rfl,out.controller.remaining,
    by rw [out.count,one]; rfl,by rw [out.read.2,List.nil_append]; exact one,
    (out.kept.other _ (by decide) (by rw [one]; decide) (lt_of_lt_of_le (by decide) lo)).trans
      (dirty _ (by decide) (by decide))⟩

def deep : Args := ⟨1,320,0,0,257,5⟩

/-- The nonempty 15 by 1 binary matrix goes through the iterative peel.
The cap is zero, but all paths pay for the collector and publication. -/
theorem zero_quota (old : Memory) (tail : Program) :
    let J := packed cross deep 2 0 2 23
    ∃ m, TreeEdge.Input J deep m ∧ Reserve J deep [] 4 m ∧
      let s := {init m with pc := 23, time := 17, peak := 0}
      ∃ k z, z ∈ (run (host 23 program tail) k s).support ∧ z.pc = 1660 ∧ z.halted = false ∧
        z.mem 100 = 1 ∧ z.mem 101 = 1 ∧ z.mem 102 = 1 ∧ z.mem 103 = 2 ∧ z.mem 116 = 0 ∧
        z.mem 117 = 0 ∧ z.mem 119 = 4 ∧ z.mem 212 = 0 ∧ z.mem 320 = 1 ∧
        (∀ i, 140 ≤ i → i < 160 → z.mem i = m i) ∧ z.mem 257 = old 257 := by
  intro J
  have b := TreeEdge.Tests.cross_valid
  have valid : J.Valid := TreeEdge.packed_valid cross (by decide : 256 < deep.mat) 2 0 2 23
    b.positive b.original b.small b.fields
  obtain ⟨m,i,res,_,dirty,μ,e,ends⟩ := fixture (xs := []) (left := 4)
    cross 2 0 2 23 old 17 0 tail (by decide : 256 < deep.acc) rfl rfl (by decide) valid
  obtain ⟨x,hx,phys,_⟩ := e.realize (List.replicate 2 (fun _ => false)) rfl deepTape
  have out := ends x hx
  have none : x.value.length = 0 := Nat.eq_zero_of_le_zero out.capacity
  have lo : 335 ≤ floorAddr J := (TreeEdge.packed_layout cross
    (by decide : 256 < deep.mat) 2 0 2 23).2.below
  have keep (q : ℕ) (h : 257 ≤ q) (u : q < 335) := out.kept.other q h
    (by rw [none]; exact h) (u.trans_le lo)
  exact ⟨m,i,res,x.ticks,x.state,phys,out.pc,out.live,out.next.dim,out.next.cols,out.next.level,
    out.next.arrivals,out.next.cap,by rw [out.controller.stored,List.nil_append,none]; rfl,
    out.controller.remaining,by rw [out.count,none]; rfl,
    (keep 320 (by decide) (by decide)).trans ((i.raw 0 0).trans (by decide)),
    fun _ l u => out.protect l u,(keep 257 le_rfl (by decide)).trans (dirty _ le_rfl (by decide))⟩

#print axioms zero_count
#print axioms zero_stride
#print axioms zero_quota
end Tests
end CVPRelease.TreeAppend
