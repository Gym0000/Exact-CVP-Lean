import ExactCVP.ReleaseTreeAppendBoundary

/-! # A signed chronological append into the last three available cells -/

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
open LeafBatch.Boundary (timeout)
open RouteBatch.Tests (rootTape)
open TreeEdge (packed)
open TreeEdge.Tests (signed signed_mark root_paths clipped)

def exactFit : Args := ⟨0,266,1,1,260,8⟩

private theorem emitted :
    let ys := SplitPaths.collect three.M 0 1
      ([timeout,timeout,timeout].map (three.reader.read three.M))
      (SplitPaths.paths (Front.groupBits 0) 0 3 rootTape)
    cw ys = [3,-3,1] ∧ ys.length = 1 := by
  simp only [List.map_cons,List.map_nil,signed_mark,root_paths]
  exact clipped

/-- Even very large old coefficients have no role in the price of the
three new stores. The second record ends exactly at the next table. -/
theorem signed_append (row : Vec 3) (old : Memory) (clock peak : ℕ) (tail : Program) :
    let J := packed three exactFit 3 1 2 37
    ∃ m, TreeEdge.Input J exactFit m ∧ Reserve J exactFit [row] 7 m ∧ Guest.Clean J.stop m ∧
      let s := {init m with pc := 37, time := clock, peak := peak}
      ∃ k z, z ∈ (run (host 37 program tail) k s).support ∧ z.pc = 1674 ∧ z.halted = false ∧
        z.mem 100 = 0 ∧ z.mem 101 = 3 ∧ z.mem 102 = 0 ∧ z.mem 103 = 3 ∧
        z.mem 116 = 1 ∧ z.mem 117 = 2 ∧ z.mem 118 = 260 ∧ z.mem 119 = 7 ∧
        z.mem 212 = 1 ∧ z.mem 113 = z.mem 115 ∧ Guest.Clean (z.mem 113).toNat z.mem ∧
        (∀ j : Fin 3, z.mem (260+j.val) = row j) ∧
        z.mem 263 = 3 ∧ z.mem 264 = -3 ∧ z.mem 265 = 1 ∧
        cw (AppendRoots.readback 3 z.mem) = cw [row] ++ [3,-3,1] ∧
        z.time ≤ clock + price J exactFit 1 ∧
        (∀ i, 140 ≤ i → i < 160 → z.mem i = m i) := by
  intro J
  obtain ⟨m,i,res,clean,_,μ,e,ends⟩ := fixture (xs := [row]) (left := 7)
    three 3 1 2 37 old clock peak tail (by decide : 256 < exactFit.acc) rfl rfl (by change 266 ≤ 266; exact le_rfl)
    (three_valid exactFit (by decide) 3 37)
  obtain ⟨x,hx,phys,eq⟩ := e.realize [timeout,timeout,timeout] rfl rootTape
  have out := ends x hx
  have spec : cw x.value = [3,-3,1] ∧ x.value.length = 1 := by rw [eq]; exact emitted
  have data := out.fresh
  rw [spec.1,wordsAt_cons,wordsAt_cons,wordsAt_cons] at data
  have prior := (PeelRAM.words_iff [row] x.state.mem 260).mp out.kept.old
  refine ⟨m,i,res,clean,x.ticks,x.state,phys,out.pc,out.live,out.next.dim,out.next.cols,
    out.next.level,out.next.arrivals,out.next.cap,?_,out.controller.ptr,out.controller.remaining,
    ?_,out.next.ptr,out.clean,fun j => prior 0 j,data.1,data.2.1,data.2.2.1,?_,?_,
    fun _ l u => out.protect l u⟩
  · rw [out.controller.stored,List.length_append,spec.2]; rfl
  · rw [out.count,spec.2]; rfl
  · have read : AppendRoots.readback 3 x.state.mem = [row]++x.value := out.read.2
    rw [read,show cw ([row]++x.value) = cw [row] ++ cw x.value from List.flatMap_append,spec.1]
  · exact out.time.trans_eq (by rw [spec.2])

/-- On every branch, including cap zero, both deterministic calls occur
after the edge. The zero-word case still pays thirteen collector ticks. -/
theorem no_words {xs : List (Vec (15*d+r))} {left : ℕ} {x}
    (p : Path J a xs left P s x) (none : x.value.length*(15*d+r) = 0) :
    ∃ v y w, Saved J a P s v ∧ TreeEdge.Branch (inner J) a P v y ∧
      run P 13 y.state = PMF.pure w ∧ run P 7 w = PMF.pure x.state ∧
      x.ticks = 2+(y.ticks+20) := by
  obtain ⟨v,y,w,save,_,_,_,edge,_,copy,post,_,_,_,_,_,ticks⟩ := p.calls
  have ret := copy.returned
  rw [copy_formula,none] at ret
  rw [none] at ticks
  exact ⟨v,y,w,save,edge,ret,post.move.run_eq,ticks⟩

#print axioms signed_append
#print axioms no_words
end Tests
end CVPRelease.TreeAppend
