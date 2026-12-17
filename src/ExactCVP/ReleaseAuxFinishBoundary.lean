import ExactCVP.ReleaseAuxFinishFixture

/-! Relocation and dirty-memory checks, with a non-reduced signed fraction.
The later occurrence of -2 must follow 2, and the two cutoff ties survive. -/

namespace CVPRelease.AuxFinish

open LinftySVP.Algorithm (Program State Memory run bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt RowAt)
open Spec (Basis Coeff)
open ForestLoop (Batch cursor)

namespace Test
open TabSelect.Test (X y A t c qSq xs zs representation as_rows)
open TabAllocate.Test (side side_same)

def problem : Problem 2 1 := ⟨293,298,c,X,y,A,t,qSq,representation⟩

noncomputable def initial (s : Memory) := side ((s.update 113 300).update 150 5)

theorem input (s : Memory) : Input problem 300 5 (initial s) := by
  have h := TabAllocate.Test.retained ((s.update 113 300).update 150 5) (F := 300) le_rfl
  have r := h.durable
  refine ⟨⟨h.matrixHigh,h.targetHigh,h.matrixEnd,h.targetEnd,h.matrix,h.target⟩,
    ⟨r.ambient,r.stride,r.matrix,r.target,r.rank,r.scale,r.numerator,r.denominator⟩,?_,?_⟩
  all_goals rw [initial,side_same _ (by decide) (by decide)]
  all_goals norm_num [Finsupp.update_apply]

/-- Even cells 300 through 307 may hold arbitrary words before the first
store. At the boundary the original numerator is in 306, while register
146 contains 308. The forest subsequently receives this value in 118. -/
theorem reserve (s : Memory) (front back : Program) (time peak : ℕ) :
    let P := front ++ (bootProgram front.length ++ back)
    let x : State := ⟨front.length,initial s,false,time,peak⟩
    ∃ a u, Booted P problem 300 5 x a u ∧ run P 34 x = PMF.pure a ∧
      a.mem 113 = 308 ∧ a.mem 146 = 308 ∧ a.mem 306 = 3 ∧
      WordsAt u.mem 300 [2,1,293,298,2,6,3,24] ∧ u.mem 118 = 308 ∧ u.mem 117 = 0 ∧
      u.mem 150 = 5 ∧ u.pc = front.length+121 ∧
      ∀ q ≥ 308, u.mem q = s q := by
  intro P x
  obtain ⟨a,u,e⟩ := boot (s := x) (input s) (by decide) rfl (site bootProgram front back)
  have post := e.init.post
  have words := post.saved.block
  have stored := ForestArgs.high_words e.setup.frame (by decide : 256 < 300) words
  refine ⟨a,u,e,e.init.path.span.run,post.free,post.args.pointer,wordsAt_get words 6 (by decide),
    stored,e.setup.result.base,e.setup.result.used,?_,e.pc,?_⟩
  · have fr := e.prefixes _ le_rfl u (by rw [e.path];simp)
    exact (fr.1.stable 150 le_rfl (by decide)).trans (input s).index
  · intro q hq
    rw [e.setup.high q (by omega),post.above q hq]
    change initial s q = s q
    rw [initial,side_same _ (by omega) (by omega)]
    simp [Finsupp.update_apply,show q ≠ 150 by omega,show q ≠ 113 by omega]

def eightBatch : Batch := ⟨0,1,0,5,5,2,308⟩

theorem initial_tail {s : Memory} (tail : Guest.Clean 330 s) : Guest.Clean 330 (initial s) := by
  intro q hq
  rw [initial,side_same _ (by omega) (by omega)]
  simp [Finsupp.update_apply,show q ≠ 150 by omega,show q ≠ 113 by omega,tail _ hq]

/-- There are two unused root slots and a further gap before the true
cursor. None of these cells is charged as a live coefficient. -/
theorem relocated (s : Memory) (tail : Guest.Clean 330 s) (front back : Program) (time peak : ℕ) :
    let P := front ++ (program front.length ++ back)
    let a := state eightBatch (prepared (initial s)) xs 330 front.length time peak
    a.mem 146 = 308 ∧
    ∃ b z j, Execution P eightBatch problem xs a b z j ∧
      run P (24+j) a = PMF.pure z ∧ z.pc = front.length+485 ∧ 24+j ≤ 3854 ∧
      b.mem 146 = 3 ∧ z.mem 146 = 3 ∧ z.mem 306 = 3 ∧
      z.mem 117 = 8 ∧ z.mem 41 = 5 ∧ z.mem 218 = 362 ∧ z.mem 113 = 370 ∧
      TrimRAM.readRows 1 z.mem = zs ∧ WordsAt z.mem 362 [-1,2,-2,0,1] ∧
      Guest.Clean 370 z.mem ∧ z.mem 150 = 5 ∧ z.mem 159 = s 159 ∧ z.mem 329 = s 329 := by
  intro P a
  have saved := (init_exact (input s)).2
  have clean := dirty_tail (input s) (by decide : 300+8 ≤ 330) (initial_tail tail)
  have r : ForestLoop.Ready eightBatch (prepared (initial s)) 6 0 xs a :=
    ready (by decide) (by decide) (by decide) (by decide) clean front.length time peak
  have old : a.mem 146 = 308 := (r.frame.fixed 146 (by decide) (by decide)).trans saved.args.pointer
  have loc : At P a.pc (program a.pc) := site program front back
  obtain ⟨b,z,j,e⟩ := placed r (D := problem) saved.saved loc
  have out := e.result
  have cur : cursor a = 330 := state_cursor ..
  rw [cur] at out
  change problem.Handoff 308 330 xs z.mem at out
  have eq : problem.select xs = zs := as_rows
  have cells := out.cells
  rw [eq] at cells
  have words := Edge.rowAt_iff_words.mp (Edge.tableAt_iff_flat.mp cells)
  have le := e.path.bound
  obtain ⟨_,mag,k,cap,_,_⟩ := TabSelect.Test.sample_cost
  change 24+j ≤ 24 + TabAllocate.ticks 2 1 8 (DedupPayload.dataWidth xs.get)
    (TableRows.distinct xs).length at le
  rw [TabAllocate.ticks,mag,k,cap] at le
  have keep := saved.kept.trans (e.kept r) (by decide)
  refine ⟨old,b,z,j,e,e.path.path,e.pc,le,e.loaded.ports.durable.numerator,
    out.value.original.ports.durable.numerator,wordsAt_get (e.metadata r saved.saved).block 6
      (by decide),out.controller.stored,out.count.trans (by rw [eq];rfl),out.ptr,out.free,
    out.read.trans eq,words,out.tail,(keep.stable 150 le_rfl (by decide)).trans (input s).index,
    ?_,?_⟩
  · rw [keep.stable 159 (by decide) (by decide),initial,side_same _ (by decide) (by decide)]
    simp [Finsupp.update_apply]
  · have pre := (e.prefixes r _ le_rfl z (by rw [e.path.path];simp)).2.1
    rw [pre.old 329 (by decide) (by rw [cur]; decide)]
    dsimp only [a,state]
    rw [header_kept _ _ _ _ _ (by decide),outside _ _ _ _ (.inr (by decide)),
      saved.above 329 (by decide),initial,side_same _ (by decide) (by decide)]
    simp [Finsupp.update_apply]

#print axioms reserve
#print axioms relocated
end Test
end CVPRelease.AuxFinish
