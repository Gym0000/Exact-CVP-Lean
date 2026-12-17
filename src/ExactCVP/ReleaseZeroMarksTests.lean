import ExactCVP.ReleaseZeroMarksSeries

/-! # Boundary and placement tests for the actual producer and continuation -/

namespace CVPRelease.ZeroMarks

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LeafBatch (Row Header)
open CVPRelease.Flow (Segment Exit)
open CVP.BinaryFiber
open Guest (Clean)

namespace Boundary

variable {F n u p k : ℕ} {m : Memory} {s : State} {P : Program} {yes : Text}

/-- Install only the four runtime arguments. All former descriptor
registers and every high word keep their arbitrary prior contents. -/
noncomputable def install (m : Memory) (N F n u : ℕ) :=
  (((m.update 221 N).update 225 n).update 227 F).update 230 u

theorem install_ok (m : Memory) (N F n u : ℕ) :
    Input N F n u (install m N F n u) ∧
    ∀ l, l ≠ 221 → l ≠ 225 → l ≠ 227 → l ≠ 230 → install m N F n u l = m l := by
  refine ⟨⟨⟨?_,?_,?_⟩,?_⟩,?_⟩
  · simp [install,Finsupp.update_apply]
  · simp [install,Finsupp.update_apply]
  · simp [install,Finsupp.update_apply]
  · simp [install,Finsupp.update_apply]
  · intro l a b c d
    simp [install,Finsupp.update_apply,a,b,c,d]

theorem stale (hi : 256 < F) (fresh : Clean F m) (n u : ℕ) :
    Runs (window F n u) text (install m 0 F n u) 9 emptySet (Rows F n u (zeros n u)) := by
  obtain ⟨a,fr⟩ := install_ok m 0 F n u
  apply empty_runs _ hi a
  intro l b
  rw [fr l (by omega) (by omega) (by omega) (by omega)]
  exact fresh l b

theorem zero_arrivals (hi : 256 < F) (a : Input 0 F n 0 s.mem) (fresh : Clean F s.mem)
    (shape : Shape p k s.mem) (live : s.halted = false)
    (code : At P s.pc (image (full yes) s.pc)) :
    Counts P s 43 0 ∧
    (∀ y ∈ (run P 9 s).support, y.mem 219 = (F : ℤ) ∧ LeafBatch.read n y.mem = []) ∧
    ∀ y ∈ (run P 43 s).support, y.pc = s.pc+(lowered (full yes)).size ∧
      y.halted = false ∧ observe n y.mem = [] := by
  have count := (empty_full_count hi a fresh shape live code).2
  have done := (empty_memory hi a fresh (zeros_law n 0) shape live code).2
  obtain ⟨_,e⟩ := empty_placed (yes := yes) hi a fresh live code.first
  have eq : 9+routeTicks p k 0 = 43 := by
    rw [routeTicks,TapeRAM.tape_ticks,RouteTape.listTicks,RouteTape.loopTicks]
    simp
  rw [eq,Nat.mul_zero] at count
  rw [eq] at done
  refine ⟨count,?_,?_⟩
  · intro y hy
    rw [e.returned,PMF.mem_support_pure_iff] at hy
    subst y
    exact ⟨by simpa [stop] using e.output.cursor,by simp [e.output.read,zeros]⟩
  · intro y hy
    obtain ⟨pc,on,len,_⟩ := done y hy
    exact ⟨pc,on,List.length_eq_zero_iff.mp len⟩

theorem rank_zero (hi : 256 < F) (a : Input 0 F 0 u s.mem) (fresh : Clean F s.mem)
    (live : s.halted = false) (code : At P s.pc (image (gate yes) s.pc)) :
    ∃ z, Empty yes P s z F 0 u ∧ z.mem 219 = (F : ℤ) ∧ LeafBatch.flat z.mem = [] ∧
      LeafBatch.read 0 z.mem = List.replicate u 0 ∧ (LeafBatch.read 0 z.mem).length = u := by
  obtain ⟨z,e⟩ := empty_placed hi a fresh live code
  refine ⟨z,e,by simpa [stop] using e.output.cursor,?_,e.output.read,?_⟩
  · apply List.length_eq_zero_iff.mp
    rw [e.output.flat,PickRow.flat_length,Nat.mul_zero]
  · rw [e.output.read,zeros_length]

/-- Every route seed really occurs. No positivity is needed on rank,
group width, depth, or arrival count. -/
theorem every_seed (hi : 256 < F) (a : Input 0 F n u s.mem) (fresh : Clean F s.mem)
    (shape : Shape p k s.mem) (live : s.halted = false)
    (code : At P s.pc (image (full yes) s.pc)) (t : Seed p k u) :
    ∃ v ∈ (run P (9+routeTicks p k u) s).support,
      observe n v.mem = (SplitPaths.paths p k u t).zip (zeros n u) ∧
      Stored F n u p k (zeros n u) t v.mem := by
  obtain ⟨z,e⟩ := empty_placed (yes := yes) hi a fresh live code.first
  have loc : At P z.pc (image routes z.pc) := e.path.pc ▸ code.second
  have bound : 256 < stop F n u := by unfold stop; omega
  obtain ⟨out,h⟩ := routes_placed bound (e.routeInput shape) e.path.live loc
  obtain ⟨header,cursor,data,clean⟩ := retained hi e.output (h.frame t)
  have st : Stored F n u p k (zeros n u) t (out t).mem :=
    ⟨header,cursor,zeros_length ..,data,h.result t,clean⟩
  rw [run_add,e.returned,PMF.pure_bind]
  exact ⟨_,h.call.physical (TapeRAM.tapeLaw_mem t),st.read,st⟩

/-- Two occurrences with different complete paths. The last two physical
bits belong to the first chronological occurrence. -/
def exampleBits : Seed 0 1 2 := fun i => decide (i.val = 0 ∨ i.val = 3)

theorem example_paths : SplitPaths.paths 0 1 2 exampleBits = [2,1] := by decide

theorem distinct_routes (hi : 256 < F) (a : Input 0 F 0 2 s.mem) (fresh : Clean F s.mem)
    (shape : Shape 0 1 s.mem) (live : s.halted = false)
    (code : At P s.pc (image fullText s.pc)) :
    Counts P s (9+routeTicks 0 1 2) 4 ∧
    ∃ v ∈ (run P (9+routeTicks 0 1 2) s).support,
      observe 0 v.mem = [(2,0),(1,0)] ∧ (LeafBatch.read 0 v.mem).count 0 = 2 := by
  obtain ⟨v,hv,eq,st⟩ := every_seed (yes := LeafBatch.text) hi a fresh shape live code exampleBits
  rw [example_paths] at eq
  refine ⟨(empty_full_count (yes := LeafBatch.text) hi a fresh shape live code).2,
    v,hv,eq,?_⟩
  rw [st.header.read st.length st.data,zeros]
  simp

/-- Neither the header nor the address after the destination is used
as a sentinel. These six payload cells can all start nonzero. -/
theorem dirty_six (a : Args 257 3 2 s.mem) (live : s.halted = false)
    (code : At P s.pc (image writeZeros s.pc)) :
    ∃ z, run P 51 s = PMF.pure z ∧ z.mem 219 = 263 ∧
      (∀ i < 6, z.mem (257+i) = 0) ∧ z.mem 263 = s.mem 263 ∧
      Chunks.Follows P s (writeLog 257 3 2) := by
  obtain ⟨v,e,h,_,obs⟩ := write_exact (by decide : 256 < 257) a
  obtain ⟨z,mem,ret⟩ := PickRow.returning live e.steps e.frame e.writes
  subst v
  exact ⟨z,(ret.placed P code _ le_rfl).run,h.cursor,fun i b => h.cleared i (Nat.zero_le _) b,
    ret.frame _ (writeSet_out (by decide) (.inr le_rfl)),obs P s rfl live code⟩

theorem positive_jump (a : Input 1 F n u s.mem) (live : s.halted = false)
    (code : At P s.pc (image text s.pc)) :
    ∃ x, run P 1 s = PMF.pure x ∧ x.pc = s.pc+9 ∧ x.mem = s.mem ∧
      At P x.pc (LeafBatch.image x.pc) := by
  obtain ⟨x,one,mem,_,pc,_,placed⟩ :=
    positive_entry (yes := LeafBatch.text) a (by decide) live code
  exact ⟨x,one,pc,mem,placed⟩

variable {d r D c : ℕ}

def sourceOf (q : EndLeaf.Request d r D c) : Source d r D c :=
  ⟨q.A,q.hk,q.t,q.Q,q.nOrig,q.i,q.J,q.xs,q.M⟩

/-- Simultaneous satisfiability of the positive input conventions.
The tape and temporary vector retain the arbitrary prior contents. -/
theorem packed_entry (q : EndLeaf.Request d r D c) (u H Y pc p k : ℕ)
    (old : Memory) (fresh : Clean (EndLeaf.destBase q.base) old) :
    let J := LeafBatch.packed q u H Y (pc+9)
    ∃ m, Input q.xs.length J.dst (15*d+r) u m ∧ Shape p k m ∧ J.Input m ∧ Clean J.dst m ∧
      (∀ i : Fin q.reader.count, m (J.a.src+i.val) = old (J.a.src+i.val)) ∧
      ∀ i : Fin (15*d+r), m (J.a.vec+i.val) = old (J.a.vec+i.val) := by
  intro J
  obtain ⟨m,h,tape,tmp,tail⟩ := LeafBatch.packed_input q u H Y (pc+9) old
  have b : J.Layout := LeafBatch.packed_layout ..
  let v := (m.update 18 p).update 19 k
  have keep (l : ℕ) (hi : 19 < l) : v l = m l := by
    simp [v,Finsupp.update_apply,show l ≠ 18 by omega,show l ≠ 19 by omega]
  have ready : J.Input v := ⟨(keep _ (by decide)).trans h.count,
    LeafBatch.input_keep b h.leaf (fun l lo _ => keep l (by omega))⟩
  let z := install v q.xs.length J.dst (15*d+r) u
  obtain ⟨args,fr⟩ := install_ok v q.xs.length J.dst (15*d+r) u
  have frame : SameOutside (LeafBatch.scratch J) v z := by
    intro l away
    simp only [LeafBatch.scratch,Finset.mem_union,mem_rg] at away
    exact fr l (by omega) (by omega) (by omega) (by omega)
  have high (l : ℕ) (lo : 256 < l) : z l = m l :=
    (fr l (by omega) (by omega) (by omega) (by omega)).trans (keep l (by omega))
  have sh : Shape p k z := by
    constructor <;> simp [z,install,v,Finsupp.update_apply]
  refine ⟨z,args,sh,ready.dirty b frame,?_,?_,?_⟩
  · intro l hl
    exact (high l (b.high.trans_le hl)).trans ((tail l hl).trans (fresh l hl))
  · intro i
    have := b.first.reader.srcHigh
    exact (high _ (by omega)).trans (tape i)
  · intro i
    have := b.first.reader.vecHigh
    exact (high _ (by omega)).trans (tmp i)

/-- A genuine positive child, with arbitrary entry clock, host offset
and caller suffix. The signed three-coordinate sampler and both route
arrays run to the common return PC. -/
theorem positive_full (pc clock peak : ℕ) (tail : Program) :
    let q := EndLeaf.Boundary.three
    let J := LeafBatch.packed q 2 1 2 (pc+9)
    let P := EndLeaf.Boundary.host pc fullText tail
    ∃ m, Input q.xs.length J.dst 3 2 m ∧ Shape 0 1 m ∧
      let s : State := {mem := m, pc := pc, halted := false, time := clock, peak := peak}
      ∃ y j, y ∈ (run P j s).support ∧ y.pc = pc+649 ∧ y.halted = false ∧
        (observe 3 y.mem).length = 2 ∧
        Spent P s y j (Front.recordBits q.reader.count 0 1*2) := by
  intro q J P
  obtain ⟨m,args,shape,input,fresh,_⟩ :=
    packed_entry q 2 1 2 pc 0 1 0 (fun _ _ => rfl)
  refine ⟨m,args,shape,?_⟩
  intro s
  have good : J.Valid := LeafBatch.Boundary.three_valid 2 (pc+9)
  have ready : (sourceOf q).ready J.a J.p J.dst 2 1 2 pc s.mem := fun _ => ⟨good,input⟩
  obtain ⟨μ,ν,h,_,spent,_⟩ :=
    (sourceOf q).placed_full (s := s) J.a J.p J.dst 2 1 2 good.layout.high args fresh
      ready shape rfl (EndLeaf.Boundary.host_at pc fullText tail)
  obtain ⟨x,hx⟩ := ν.support_nonempty
  obtain ⟨_,_,out,on,_⟩ := h.returns x hx
  exact ⟨_,_,h.segment.physical x hx,out,on,(h.all_paths x hx).2.1,spent x hx⟩

#print axioms stale
#print axioms zero_arrivals
#print axioms rank_zero
#print axioms every_seed
#print axioms example_paths
#print axioms distinct_routes
#print axioms dirty_six
#print axioms positive_jump
#print axioms packed_entry
#print axioms positive_full

end Boundary
end CVPRelease.ZeroMarks
