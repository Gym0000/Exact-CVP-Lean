import ExactCVP.ReleaseTreeEdgeBoundary

/-! # Zero counts, zero stride, and a real cross term in a 15 by 1 matrix -/

namespace CVPRelease.TreeEdge

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPRelease.Flow (Segment Exit)
open LeafBatch (Job Row Route)
open FlagImage (Stage)
open CVP.IntegerAveraging (Vec)

variable {d r D c : ℕ} {J : Job d r D c} {P : Program} {s z : State}

namespace Tests
open LinftySVP.Algorithm (init)
open EndLeaf.Boundary (host)
open LeafBatch.Boundary (rankZero)
open RouteBatch.Tests (rootTape deepTape deep_values)

theorem rank_valid (k pc : ℕ) : (packed rankZero rootArgs k 0 0 pc).Valid := by
  have b := LeafBatch.Boundary.zero_valid k pc
  exact packed_valid rankZero (by decide) k 0 0 pc b.positive b.original b.small b.fields

/-- Even with no marks and positive quota the caller gets a live return. -/
theorem zero_count (old : Memory) (tail : Program) :
    let J := packed rankZero rootArgs 0 0 0 9
    ∃ m, Input J rootArgs m ∧
      let s := {init m with pc := 9, time := 11, peak := 1}
      ∃ k z, z ∈ (run (host 9 program tail) k s).support ∧ z.pc = 1617 ∧
        z.halted = false ∧ read J rootArgs z.mem = ⟨[],[],[]⟩ ∧
        z.mem 212 = 0 ∧ z.mem 204 = 1 ∧ z.mem 119 = 8 := by
  intro J
  obtain ⟨m,h,_,ν,e,ends⟩ := fixture rankZero rootArgs 0 0 0 9 (by decide)
    (rank_valid 0 9) old 11 1 tail
  obtain ⟨w,hw⟩ := ν.support_nonempty
  obtain ⟨o,obs⟩ := ends w hw
  obtain ⟨len,plen,val⟩ := (e.branch hw).shape (rank_valid 0 9).layout
  have marks := List.eq_nil_of_length_eq_zero len
  have paths := List.eq_nil_of_length_eq_zero plen
  have none : w.value.output = [] := by rw [val,marks,paths]; rfl
  have empty : w.value = ⟨[],[],[]⟩ := by
    exact (show w.value = ⟨w.value.marks,w.value.paths,w.value.output⟩ from rfl).trans
      (by rw [marks,paths,none])
  exact ⟨m,h,w.ticks,w.state,e.segment.physical w hw,o.pc,o.live,obs.trans empty,
    o.count.trans (by rw [none]; rfl),o.debit.trans (by rw [none]; rfl),o.append.remaining⟩

private theorem zero_rows (xs : List (Row 0)) (len : xs.length = 3) :
    xs = [fun _ => 0,fun _ => 0,fun _ => 0] := by
  have eq : xs = List.replicate xs.length (fun _ => 0) := by
    apply List.ext_getElem
    · rw [List.length_replicate]
    · intro i _ _
      exact funext fun j => Fin.elim0 j
  exact eq.trans (by rw [len]; rfl)

private theorem zero_collect :
    (SplitPaths.collect rankZero.M 0 1 [fun _ => 0,fun _ => 0,fun _ => 0] [2,2,3]).length = 1 :=
  by decide

/-- At rank zero three marks occupy no cells. Their count still controls
the route writer, and a genuine hit returns one empty vector. -/
theorem zero_stride (old : Memory) (tail : Program) :
    let J := packed rankZero rootArgs 3 0 0 19
    ∃ m, Input J rootArgs m ∧
      let s := {init m with pc := 19, time := 12, peak := 0}
      ∃ k z, z ∈ (run (host 19 program tail) k s).support ∧ z.pc = 1627 ∧
        z.halted = false ∧ (read J rootArgs z.mem).marks.length = 3 ∧
        (read J rootArgs z.mem).paths = [2,2,3] ∧
        z.mem 212 = 1 ∧ z.mem 110 = z.mem 111 ∧ (PeelRAM.readback 0 z.mem).length = 1 := by
  intro J
  have b := rank_valid 3 19
  obtain ⟨m,h,_,ν,e,ends⟩ := fixture rankZero rootArgs 3 0 0 19 (by decide) b old 12 0 tail
  obtain ⟨w,hw,phys,val⟩ := e.realize (List.replicate 3 (fun _ => false)) rfl rootTape
  obtain ⟨o,obs⟩ := ends w hw
  obtain ⟨len,_,collect⟩ := (e.branch hw).shape b.layout
  have paths : w.value.paths = [2,2,3] := (congrArg Sample.paths val).trans root_paths
  have one : w.value.output.length = 1 := by
    rw [collect,zero_rows _ len,paths]
    exact zero_collect
  have eq : w.state.mem 110 = w.state.mem 111 := by
    rw [o.routes]; exact o.base
  exact ⟨m,h,w.ticks,w.state,phys,o.pc,o.live,
    (congrArg (fun x => x.marks.length) obs).trans len,(congrArg Sample.paths obs).trans paths,
    o.count.trans (by rw [one]; rfl),eq,(congrArg List.length o.value).trans one⟩

open EndLeaf.Boundary (key)
open RationalChart

def cross : EndLeaf.Request 1 1 16 0 :=
  ⟨(fun i j => if i.val = j.val then Exact.integer 1 else Exact.zero),
    Nat.zero_le _,fun _ => Exact.zero,Exact.integer 1,1,0,1,[EndLeaf.Boundary.signed],by decide,key⟩

def deepArgs : Args := ⟨1,320,0,7,257,5⟩

theorem cross_valid : (packed cross deepArgs 2 0 2 23).Valid := by
  refine packed_valid cross (by decide) 2 0 2 23 (by change 0 < Exact.integer 1; decide)
    (by change 0 < (1 : ℕ); decide) ?_ ?_
  · change ∀ i : Fin 1, ∀ j : Fin 16, (([EndLeaf.Boundary.signed].get i) j).natAbs.size ≤ 2
    intro i j
    fin_cases i
    change (EndLeaf.Boundary.signed j).natAbs.size ≤ 2
    unfold EndLeaf.Boundary.signed
    split_ifs <;> decide
  · constructor <;> intro i <;> exact Fin.elim0 i

/-- Positive rank, a nonempty binary matrix, two marks routed
at depth one with a zero quota, and arbitrary prior memory at all work addresses. -/
theorem cross_run (old : Memory) (tail : Program) :
    let J := packed cross deepArgs 2 0 2 23
    ∃ m, Input J deepArgs m ∧
      (∀ i, floorAddr J ≤ i → m i = old i) ∧
      let s := {init m with pc := 23, time := 17, peak := 0}
      ∃ k z, z ∈ (run (host 23 program tail) k s).support ∧ z.pc = 1631 ∧
        z.halted = false ∧ z.mem 257 = old 257 ∧ z.mem 320 = 1 ∧ z.mem 334 = 0 ∧
        (read J deepArgs z.mem).paths = [116,643] ∧ PeelRAM.readback 16 z.mem = [] ∧
        z.mem 212 = 0 ∧ z.mem 204 = 0 ∧ z.mem 117 = 7 ∧ z.mem 119 = 5 := by
  intro J
  obtain ⟨m,h,dirty,ν,e,ends⟩ := fixture cross deepArgs 2 0 2 23 (by decide) cross_valid old 17 0 tail
  have lo : 335 ≤ floorAddr J := (packed_layout cross (by decide : 256 < deepArgs.mat) 2 0 2 23).2.below
  obtain ⟨w,hw,phys,val⟩ := e.realize (List.replicate 2 (fun _ => false)) rfl deepTape
  obtain ⟨o,obs⟩ := ends w hw
  obtain ⟨_,empty,count,left⟩ := zero_quota e cross_valid.layout rfl hw
  have paths : w.value.paths = [116,643] :=
    (congrArg Sample.paths val).trans deep_values.2.2.2
  refine ⟨m,h,fun i hi => dirty i (by omega) (.inr hi),w.ticks,w.state,phys,o.pc,o.live,
    (o.old 257 (by decide) (lt_of_lt_of_le (by decide : 257 < 335) lo)).trans
      (dirty 257 (by decide) (.inl (by decide))),?_,?_,
    (congrArg Sample.paths obs).trans paths,empty,count,left,o.append.prior,o.append.remaining⟩
  · exact (o.raw 0 0).trans (by decide)
  · exact (o.raw 14 0).trans (by decide)

#print axioms zero_count
#print axioms zero_stride
#print axioms cross_valid
#print axioms cross_run
end Tests
end CVPRelease.TreeEdge
