import ExactCVP.ReleaseTreeEdgePhysical

/-! # Boundary laws and relocated caller fixtures -/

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

variable {a : Args} {y : Exit (Sample (15*d+r))} {ν : PMF (Exit (Sample (15*d+r)))}
open EndLeaf.Boundary (host host_at)
open LinftySVP.Algorithm (init)

theorem zero_quota (e : Execution J a P s ν) (b : J.Layout) (h : a.B = 0)
    (hy : y ∈ ν.support) :
    y.value.paths.length = J.k ∧ PeelRAM.readback (15*d+r) y.state.mem = [] ∧
    y.state.mem 212 = 0 ∧ y.state.mem 204 = 0 := by
  have p := e.branch hy
  have out := p.output b
  have nil := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (out.length.trans_eq h))
  rw [out.value,out.count,out.debit,nil,h]
  exact ⟨(p.shape b).2.1,rfl,rfl,rfl⟩

namespace Tests
open LeafBatch.Boundary (rankZero timeout)
open EndLeaf.Boundary (three)
open RouteBatch.Tests (rootTape root_values)

/-- One caller with a nonzero program counter and an arbitrary continuation.
Every high cell outside the finite input data interval starts unchanged. -/
theorem fixture (q : EndLeaf.Request d r D c) (a : Args) (k H Y pc : ℕ)
    (high : 256 < a.mat) (b : (packed q a k H Y pc).Valid)
    (old : Memory) (clock peak : ℕ) (tail : Program) :
    let J := packed q a k H Y pc
    let P := host pc program tail
    ∃ m, Input J a m ∧
      (∀ i, 256 < i → (i < a.mat ∨ floorAddr J ≤ i) → m i = old i) ∧
      let s := {init m with pc := pc, time := clock, peak := peak}
      ∃ ν, Execution J a P s ν ∧
        ∀ y ∈ ν.support, Ret J a s y.value.output y.state ∧ read J a y.state.mem = y.value := by
  intro J P
  have g := (packed_layout q high k H Y pc).2
  obtain ⟨m,input,free⟩ := packed_input q high k H Y pc old
  refine ⟨m,input,free,?_⟩
  intro s
  obtain ⟨ν,e⟩ := placed (s := s) b g input rfl rfl (host_at pc program tail)
  exact ⟨ν,e,fun _ hy => ⟨(e.branch hy).ret b.layout g input.raw rfl,(e.branch hy).read_eq b.layout⟩⟩

def rootArgs : Args := ⟨0,310,1,5,260,8⟩

def signed : Row 3 := ![3,-3,1]

theorem signed_mark : three.reader.read three.M timeout = signed := by
  apply List.ofFn_injective
  exact LeafBatch.Boundary.timeout_value.trans (by decide)

theorem clipped :
    let xs := SplitPaths.collect three.M 0 1 [signed,signed,signed] [2,2,3]
    cw xs = [3,-3,1] ∧ xs.length = 1 := by decide

theorem root_paths :
    SplitPaths.paths (Front.groupBits 0) 0 3 rootTape = [2,2,3] := root_values.2.2.2

private theorem signed_marks {J : Job 0 3 3 1} (threeCount : J.k = 3) (eq : J.q = three) :
    [signed,signed,signed] ∈ (markLaw J).support := by
  rw [show markLaw J = LeafBatch.joint J.q J.k from (TreeLaw.marks ..).symm,
    eq,threeCount,← LeafBatch.image_law,PMF.mem_support_map_iff]
  refine ⟨[timeout,timeout,timeout],LeafBatch.tapes_supported three [timeout,timeout,timeout],?_⟩
  exact congrArg (fun v => [v,v,v]) signed_mark

private def SignedResult (xs : List (Row 3)) : Prop :=
  cw xs = [3,-3,1] ∧ xs.length = 1

private theorem signed_clip {J : Job 0 3 3 1} (eq : J.q = three) :
    SignedResult (observe J rootArgs [signed,signed,signed] [2,2,3]).output := by
  simp only [observe,eq,rootArgs,SignedResult]
  exact clipped

private theorem signed_exit {J : Job 0 3 3 1} {ν : PMF (Exit (Sample 3))}
    (e : Execution J rootArgs P s ν)
    (ends : ∀ y ∈ ν.support, Ret J rootArgs s y.value.output y.state ∧
      read J rootArgs y.state.mem = y.value)
    (threeCount : J.k = 3) (eq : J.q = three) :
    ∃ k z, z ∈ (run P k s).support ∧ Ret J rootArgs s (PeelRAM.readback 3 z.mem) z ∧
      (read J rootArgs z.mem).marks = [signed,signed,signed] ∧
      (read J rootArgs z.mem).paths = [2,2,3] ∧
      cw (PeelRAM.readback 3 z.mem) = [3,-3,1] ∧ z.mem 212 = 1 ∧ z.mem 204 = 0 := by
  have marks := signed_marks threeCount eq
  have hit : observe J rootArgs [signed,signed,signed] [2,2,3] ∈ (ν.map Exit.value).support := by
    rw [e.distribution,jointLaw,PMF.mem_support_bind_iff]
    refine ⟨_,marks,?_⟩
    rw [conditional,threeCount,SplitPaths.routeWords,PMF.map_comp,PMF.mem_support_map_iff]
    exact ⟨rootTape,TapeRAM.tapeLaw_mem _,congrArg (observe J rootArgs _) root_paths⟩
  obtain ⟨w,hw,val⟩ := (PMF.mem_support_map_iff ..).mp hit
  obtain ⟨o,obs⟩ := ends w hw
  have readW := obs.trans val
  have spec : SignedResult w.value.output := by rw [val]; exact signed_clip eq
  unfold SignedResult at spec
  refine ⟨w.ticks,w.state,e.segment.physical w hw,?_,
    congrArg Sample.marks readW,congrArg Sample.paths readW,
    (congrArg cw o.value).trans spec.1,?_,?_⟩
  · erw [o.value]; exact o
  · rw [o.count,spec.2]; rfl
  · rw [o.debit,spec.2]; rfl

/-- Three real signed records. Repeated route 2 does not suppress a
chronological occurrence. The unit cap is exhausted. -/
theorem signed_run (old : Memory) (clock peak : ℕ) (tail : Program) :
    let J := packed three rootArgs 3 1 2 37
    let P := host 37 program tail
    ∃ m, Input J rootArgs m ∧
      (∀ i, floorAddr J ≤ i → m i = old i) ∧
      let s := {init m with pc := 37, time := clock, peak := peak}
      ∃ k z, z ∈ (run P k s).support ∧ z.pc = 1645 ∧ z.halted = false ∧
        (read J rootArgs z.mem).marks = [signed,signed,signed] ∧
        (read J rootArgs z.mem).paths = [2,2,3] ∧
        cw (PeelRAM.readback 3 z.mem) = [3,-3,1] ∧ z.mem 212 = 1 ∧ z.mem 204 = 0 ∧
        z.mem 117 = 5 ∧ z.mem 118 = 260 ∧ z.mem 119 = 8 ∧ z.mem 260 = old 260 := by
  intro J P
  have b := LeafBatch.Boundary.three_valid 3 37
  have valid : J.Valid := packed_valid three (by decide : 256 < rootArgs.mat) 3 1 2 37
    b.positive b.original b.small b.fields
  obtain ⟨m,h,dirty,ν,e,ends⟩ := fixture three rootArgs 3 1 2 37 (by decide) valid old clock peak tail
  have lo : 310 ≤ floorAddr J := (Nat.le_add_right rootArgs.mat (15*0*3)).trans
    (packed_layout three (by decide : 256 < rootArgs.mat) 3 1 2 37).2.below
  refine ⟨m,h,fun i hi => dirty i (by omega) (.inr hi),?_⟩
  obtain ⟨k,w,hw,o,marks,paths,words,count,left⟩ := signed_exit e ends rfl rfl
  exact ⟨k,w,hw,o.pc,o.live,marks,paths,words,count,left,
    o.append.prior,o.append.acc,o.append.remaining,
    (o.old 260 (by decide) (lt_of_lt_of_le (by decide : 260 < 310) lo)).trans (dirty 260 (by decide) (.inl (by decide)))⟩

#print axioms fixture
#print axioms signed_mark
#print axioms clipped
#print axioms signed_run
end Tests
end CVPRelease.TreeEdge
