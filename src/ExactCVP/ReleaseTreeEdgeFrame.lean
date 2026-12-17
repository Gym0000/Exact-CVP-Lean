import ExactCVP.ReleaseTreeLaw
import ExactCVP.ReleaseLeafBatch
import ExactCVP.ReleaseRouteBatch
import ExactCVP.ReleaseFlagStage

/-! # The protected registers of the returning mark producer

Restrict the effective targets on each path of the given history. The
trace ends at that history's own exit, even when the tape changes the
duration of a call.
-/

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

open LeafBatch
open EndLeaf (freshWrites)

variable {i j : ℕ} {x : Exit (Row (15*d+r))} {y : Exit (List (Row (15*d+r)))}

def markWrites (J : Job d r D c) (i j : ℕ) := area J i j \ rg 111 89

theorem fresh_subset (b : J.Layout) :
    freshWrites J.q J.a (J.ptr i) ⊆ markWrites J i 1 := by
  intro l hl
  refine Finset.mem_sdiff.mpr ⟨area_fresh J i hl,?_⟩
  rw [mem_rg]
  intro inside
  have src := b.first.reader.srcHigh
  have vec := b.first.reader.vecHigh
  have dst : 256 < J.ptr i := b.high.trans_le (Nat.le_add_right ..)
  have bank : l ∉ ReverseRAM.bankWrites := by
    simp only [ReverseRAM.bankWrites,CenterRAM.callWrites,Finset.mem_union,CenterRAM.mem_writes,
      ScalarLoop.mem_writes,Finset.mem_insert,Finset.mem_singleton]
    omega
  simp only [freshWrites,TapeRAM.tapeWrites,TapeRAM.descriptors,TapeRAM.writerRegs,
    EndLeaf.writes,EndLeaf.tailWrites,EndLeaf.regs,PickRow.joinedWrites,
    PickRow.mem_writes,PickTicket.mem_writes,ReverseRAM.writes,MatVec.mem_writes,
    Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,mem_rg,bank,false_or] at hl
  omega

private theorem control : ctl ∈ markWrites J i j :=
  Finset.mem_sdiff.mpr ⟨low_area (by decide) le_rfl,by rw [mem_rg]; decide⟩

/-- The writer, reader and repairs here all belong to the given round. -/
theorem round_route (b : J.Layout) (a : Round J P i j s x) :
    Route P J.pc (J.pc+565) (markWrites J i 1) s x.state x.ticks := by
  obtain ⟨v,ret,rev,t,g,e,_,ticks,back⟩ := a.realization
  have code : At P s.pc (fragment ctl (.whilePos 101 (lowered body)) s.pc) := g.start.code
  have test : Route P J.pc (J.pc+565) (markWrites J i 1) s v 1 :=
    Route.jump g.start.live code.whileParts.1 g.span.run g.live (by rw [g.start.pc]; omega)
  have draw := Route.of_run (e.draw.call.physical (TapeRAM.tapeLaw_mem t))
    (e.draw.call.live t) e.draw.call.writes e.before
  have site : v.pc = J.pc+13 := g.pc
  have draw' := draw.mono (show J.pc ≤ v.pc by omega) (show v.pc+15 ≤ J.pc+565 by omega)
    (Finset.subset_union_left.trans (fresh_subset (i := i) b))
  obtain ⟨_,_,_,leaf⟩ := e.leaf t
  have endPC : (ret t).pc = v.pc+539 := (e.returned t).2.2.1
  have core := (Route.charged leaf.paid).mono
    (show J.pc ≤ (TapeRAM.tapeOut v t).pc by rw [e.draw.call.pc]; omega)
    (show (ret t).pc ≤ J.pc+565 by omega) (Finset.subset_union_right.trans (fresh_subset (i := i) b))
  obtain ⟨w,moves,edge,eq⟩ := back.moves
  have mid := moves.pc
  rw [next_size] at mid
  have sub : nextSet ⊆ markWrites J i 1 := by
    intro l hl
    have h := back_low (Finset.mem_insert_of_mem hl)
    refine Finset.mem_sdiff.mpr ⟨low_area h.1 h.2,?_⟩
    simp only [nextSet,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,mem_rg] at hl ⊢
    omega
  have copy := (Route.charged moves).mono (show J.pc ≤ (ret t).pc by omega)
    (show w.pc ≤ J.pc+565 by omega) sub
  have jump : Route P J.pc (J.pc+565) (markWrites J i 1) w x.state 2 := by
    rw [eq]
    exact Route.back_edge moves.live edge (by omega) (by omega) control
  rw [ticks]
  exact test.seq ((draw'.seq core).seq (copy.seq jump))

private theorem walk_route (b : J.Layout) {is : List Unit}
    (path : Traverse.Path (visits J P) is s y) (start : Head J P i is.length s) :
    Route P J.pc (J.pc+565) (markWrites J i is.length) s y.state y.ticks := by
  induction path generalizing i with
  | nil => exact .nil start.live
  | @cons a is s x y first _ ih =>
    obtain ⟨l,t,one⟩ : ∃ l t, Round J P l t s x := first.post
    obtain ⟨rfl,eq⟩ := start.unique one.ends.1
    have same : t = is.length := (Nat.succ.inj eq).symm
    subst t
    rw [List.length_cons,markWrites,area_cons]
    exact ((round_route b one).mono le_rfl le_rfl
      (Finset.sdiff_subset_sdiff Finset.subset_union_left (Finset.Subset.refl _))).seq
        ((ih one.ends.2).mono le_rfl le_rfl
          (Finset.sdiff_subset_sdiff Finset.subset_union_right (Finset.Subset.refl _)))

theorem producer_route (b : J.Layout) (a : History J P s y) :
    Route P J.pc (J.pc+565) (markWrites J 0 J.k) s y.state y.ticks := by
  obtain ⟨v,w,paid,first,path,off,_,ticks⟩ := a.execution
  have start := paid.pc
  rw [save_size,first.pc] at start
  have sub : saveSet ⊆ markWrites J 0 J.k := by
    intro l hl
    rw [saveSet,mem_rg] at hl
    exact Finset.mem_sdiff.mpr ⟨low_area (by omega) (by omega),by rw [mem_rg]; omega⟩
  have before := (Route.charged paid).mono (show J.pc ≤ s.pc by omega)
    (show v.pc ≤ J.pc+565 by rw [first.pc]; omega) sub
  have middle := walk_route b path (i := 0) (by rw [List.length_replicate]; exact first)
  rw [List.length_replicate] at middle
  have ctrl : ({256} : Finset ℕ) ⊆ markWrites J 0 J.k := Finset.singleton_subset_iff.mpr control
  have after := (Route.returning off.path off.start.code).mono
    (show J.pc ≤ w.state.pc by rw [off.start.pc]; omega)
    (show y.state.pc ≤ J.pc+565 by rw [off.path.pc,loop_size,off.start.pc]) ctrl
  rw [ticks]
  exact before.seq (middle.seq after)

theorem route_frame {lo hi n : ℕ} {E : Finset ℕ} (a : Route P lo hi E s z n) :
    SameOutside E s.mem z.mem := by
  obtain ⟨_,_,t⟩ := a.trace
  have f := (t.between (Nat.zero_le n) le_rfl).2
  rwa [t.start,t.finish] at f

/-- Applies directly to the Batch witness returned by LeafBatch.producer. -/
theorem low_frame (b : J.Layout) {μ} (e : Batch J P s μ) (hy : y ∈ μ.support)
    (l : ℕ) (lo : 111 ≤ l) (hi : l < 200) : y.state.mem l = s.mem l := by
  apply route_frame (producer_route b (e.path y hy))
  exact fun hit => (Finset.mem_sdiff.mp hit).2 (mem_rg.mpr ⟨lo,hi⟩)

#print axioms markWrites
#print axioms fresh_subset
#print axioms producer_route
#print axioms low_frame

end CVPRelease.TreeEdge
