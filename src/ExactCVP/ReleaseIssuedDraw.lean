import ExactCVP.ReleaseIssuedTape

/-! # Reachability of the call on a supported movement path -/

namespace CVPRelease.Issued.Boundary

open LinftySVP.Algorithm (Program State WellFormed run run_add)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered.Main (Text)
open RSA.RAM.Lib.Compose (mem_rg)
open CVPRelease.Flow (Exit Segment)
open MatVec (Mat)
open Spec (Basis)

/-- Test harness for the selected path. The caller reinstalls 204 after
the planner has used it. Branch selection is outside the tested interval. -/
def drawHost (S : Program) : Program :=
  MoveDraw.code 0 ++ ([.const 204 298] ++ (program 312 S ++ [.halt]))

def restore : Text := .atom (.const ⟨204, by decide⟩ 298)

variable {S : Program} {z : State}

theorem sites (S : Program) :
    At (drawHost S) 0 (MoveDraw.code 0) ∧
    At (drawHost S) 311 [.const 204 298] ∧
    At (drawHost S) 312 (program 312 S) := by
  have all : At (drawHost S) 0 (drawHost S) := by
    intro i _
    rw [Nat.zero_add]
  unfold drawHost at all
  have endDraw := all.right
  rw [MoveDraw.length] at endDraw
  exact ⟨all.left,endDraw.left,endDraw.right.left⟩

theorem draw (S : Program) :
    ∃ μ : PMF (Exit (NetTape.Tape 1 0)), Segment (drawHost S) before (MoveDraw.ticks 1 0) μ ∧
    ∃ y ∈ μ.support, y.value = tape ∧ y.state.pc = 311 ∧ WellFormed y.state ∧
      y.state.halted = false ∧ MovePlan.Output (1 : Basis 1 1) 293 y.state.mem (.ask request) ∧
      SameOutside (TapeRAM.tapeWrites 258 34 ∪ MovePlan.writes 292 293 1) before.mem y.state.mem := by
  obtain ⟨μ,seg,law,_,valid⟩ := MoveDraw.physical (1 : Basis 1 1) drawLayout before_spec.1
    (s := before) rfl le_rfl (sites S).1
  have yes : tape ∈ (μ.map Exit.value).support := by
    rw [law, ← TapeRAM.tapeLaw_fair]
    exact TapeRAM.tapeLaw_mem tape
  obtain ⟨y,hy,eq⟩ := (PMF.mem_support_map_iff ..).mp yes
  obtain ⟨pc,well,live,planned,_,fr,_⟩ := valid y hy
  rw [eq,prepared] at planned
  exact ⟨μ,seg,y,hy,eq,pc,well,live,planned,fr⟩

structure Ready (S : Program) (t : State) : Prop where
  pc : t.pc = 312
  live : t.halted = false
  well : WellFormed t
  site : At (drawHost S) t.pc (program t.pc S)
  planned : MovePlan.Output (1 : Basis 1 1) 293 t.mem (.ask request)
  args : QueryRAM.Args 257 293 294 1 1 1 t.mem
  left : Edge.TableAt t.mem 257 (1 : Mat 1 1)
  base : t.mem 204 = 298
  matrix : t.mem 226 = 293
  bank : Guest.Clean 298 t.mem

theorem restore_run (S : Program) (pc : z.pc = 311) (well : WellFormed z)
    (live : z.halted = false) (planned : MovePlan.Output (1 : Basis 1 1) 293 z.mem (.ask request))
    (fr : SameOutside (TapeRAM.tapeWrites 258 34 ∪ MovePlan.writes 292 293 1) before.mem z.mem) :
    ∃ t, QueryRAM.Returned drawWindow (drawHost S) z t restore 1 1 {204} ∧ Ready S t := by
  have path : Edge.ExactRun drawWindow restore z.mem (z.mem.update 204 298) 1 {204} :=
    KernelRAM.constant ⟨204,by decide⟩ 298 (by decide) (by decide) (by decide)
  have here : At (drawHost S) z.pc [.const 204 298] := pc.symm ▸ (sites S).2.1
  obtain ⟨t,mem,next,alive,span⟩ := path.steps z rfl
  have spans := span (drawHost S) live here
  have law := (spans t.pc next.ge).run
  have ret : QueryRAM.Returned drawWindow (drawHost S) z t restore 1 1 {204} := by
    refine ⟨next,alive live,le_rfl,law,QueryRAM.billed path rfl live here law (alive live),
      spans,?_,?_,?_,?_⟩
    · exact path.writes
    · exact path.writes _ _ rfl live here
    · rw [mem]; exact path.frame
    · rw [QueryRAM.charge_eq]; exact (spans t.pc next.ge).time
  have pc' : t.pc = 312 := by rw [next,pc]; rfl
  have kept (i : ℕ) (hi : i = 226 ∨ 230 ≤ i ∧ i < 236 ∨ i = 257 ∨ 298 ≤ i) :
      t.mem i = before.mem i := by
    refine (ret.frame _ (by simp; omega)).trans (fr _ ?_)
    simp only [TapeRAM.tapeWrites,TapeRAM.descriptors,TapeRAM.writerRegs,
      MovePlan.writes,MovePlan.changeWrites,Finset.mem_union,Finset.mem_insert,
      Finset.mem_singleton,mem_rg,NetFront.mem_writes,ResidueRAM.mem_writes,KernelRAM.mem_writes]
    omega
  obtain ⟨start,args,left,bank⟩ := before_spec
  obtain ⟨on,flag,factor,matrix,query⟩ := planned
  refine ⟨t,ret,pc',ret.live,ret.well well,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [pc']; exact (sites S).2.2
  · refine ⟨(ret.frame _ (by decide)).trans on, (ret.frame _ (by decide)).trans flag,
      (ret.frame _ (by decide)).trans factor, ?_,query⟩
    intro i j
    fin_cases i
    fin_cases j
    exact (ret.frame 293 (by decide)).trans (matrix 0 0)
  · exact ⟨(kept 230 (by decide)).trans args.rows, (kept 231 (by decide)).trans args.cols,
      (kept 232 (by decide)).trans args.left, (kept 233 (by decide)).trans args.right,
      (kept 234 (by decide)).trans args.dest, (kept 235 (by decide)).trans args.denom⟩
  · intro i j
    fin_cases i
    fin_cases j
    exact (kept 257 (by decide)).trans (left 0 0)
  · rw [mem]; simp
  · exact (kept 226 (by decide)).trans start.matrix
  · exact fun i hi => (kept i (by omega)).trans (bank i hi)

theorem actualAsk {ρ : ℝ} (hs : Spec.ExactSVP S ρ) :
    ∃ j ≤ MoveDraw.ticks 1 0 + 1, ∃ t ∈ (run (drawHost S) j before).support,
      Ready S t ∧ ∃ μ, Answered (drawHost S) S t 257 293 294 298 1
        (1 : Mat 1 1) 1 0 request (Rect.cost hs) μ := by
  obtain ⟨_,seg,y,hy,_,pc,well,live,planned,fr⟩ := draw S
  obtain ⟨t,ret,e⟩ := restore_run S pc well live planned fr
  refine ⟨y.ticks+1,Nat.add_le_add_right (seg.bounded _ hy) 1,t,?_,e,?_⟩
  · rw [run_add]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨y.state,seg.physical _ hy,ret.member⟩
  · apply acceptance hs full prepared e.planned askLayout e.args e.left (by decide) _
      e.base e.matrix e.bank e.live e.well e.site
    intro i j
    fin_cases i
    fin_cases j
    simp

#print axioms restore
#print axioms drawHost
#print axioms draw
#print axioms restore_run
#print axioms actualAsk

end CVPRelease.Issued.Boundary
