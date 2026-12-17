import ExactCVP.ReleaseLeafBatchRoute

/-! Concatenating the stopped paths through all physical code sites. -/

namespace CVPRelease.LeafBatch

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open PickRow (Bases)
open EndLeaf (Request FreshLayout FreshInput FreshExecution freshWrites freshText)
open CVPRelease.Flow (Segment Exit)

variable {d r D c : ℕ}
variable {J : Job d r D c} {m u v : Memory} {i j : ℕ} {s z : State} {P : Program}

variable {x : Exit (Row (15*d+r))} {y : Exit (List (Row (15*d+r)))}

/-- The iteration covers the actual uniform tape writer and exactly
the supported suffix selected by its realized output. Its write interval
for final coefficients contains only this row. -/
theorem Round.route (a : Round J P i j s x) :
    Route P J.pc (J.pc+565) (area J i 1) s x.state x.ticks := by
  obtain ⟨v,ret,rev,t,g,e,_,ticks,back⟩ := a.realization
  have code : At P s.pc (fragment ctl (.whilePos 101 (lowered body)) s.pc) := g.start.code
  have test : Route P J.pc (J.pc+565) (area J i 1) s v 1 :=
    Route.jump g.start.live code.whileParts.1 g.span.run g.live (by rw [g.start.pc]; omega)
  have draw := Route.of_run (e.draw.call.physical (TapeRAM.tapeLaw_mem t))
    (e.draw.call.live t) e.draw.call.writes e.before
  have site : v.pc = J.pc+13 := g.pc
  have draw' := draw.mono (show J.pc ≤ v.pc by omega) (show v.pc+15 ≤ J.pc+565 by omega)
    (Finset.subset_union_left.trans (area_fresh J i))
  obtain ⟨_,_,_,leaf⟩ := e.leaf t
  have exitPC : (ret t).pc = v.pc+539 := (e.returned t).2.2.1
  have core := (Route.charged leaf.paid).mono
    (show J.pc ≤ (TapeRAM.tapeOut v t).pc by rw [e.draw.call.pc]; omega)
    (show (ret t).pc ≤ J.pc+565 by omega) (Finset.subset_union_right.trans (area_fresh J i))
  obtain ⟨w,moves,edge,eq⟩ := back.moves
  have midPC := moves.pc
  rw [next_size] at midPC
  have sub : nextSet ⊆ area J i 1 := by
    intro l hl
    have h := back_low (Finset.mem_insert_of_mem hl)
    exact low_area h.1 h.2
  have copy := (Route.charged moves).mono (show J.pc ≤ (ret t).pc by omega)
    (show w.pc ≤ J.pc+565 by omega) sub
  have jump : Route P J.pc (J.pc+565) (area J i 1) w x.state 2 := by
    rw [eq]
    exact Route.back_edge moves.live edge (by omega) (by omega) (low_area (by decide) le_rfl)
  rw [ticks]
  exact test.seq ((draw'.seq core).seq (copy.seq jump))

theorem path_route {is : List Unit} (path : Traverse.Path (visits J P) is s y)
    (start : Head J P i is.length s) :
    Route P J.pc (J.pc+565) (area J i is.length) s y.state y.ticks := by
  induction path generalizing i with
  | nil => exact .nil start.live
  | @cons a is s x y first _ ih =>
    obtain ⟨l,t,one⟩ : ∃ l t, Round J P l t s x := first.post
    obtain ⟨rfl,eq⟩ := start.unique one.ends.1
    have same : t = is.length := (Nat.succ.inj eq).symm
    subst t
    rw [List.length_cons,area_cons]
    exact (one.route.mono le_rfl le_rfl Finset.subset_union_left).seq
      ((ih one.ends.2).mono le_rfl le_rfl Finset.subset_union_right)

/-- All the write checks stop at this history's actual exit, including
the final failed test, independently of other samples' running times. -/
theorem History.route (a : History J P s y) :
    Route P J.pc (J.pc+565) (area J 0 J.k) s y.state y.ticks := by
  obtain ⟨v,w,paid,first,path,off,_,ticks⟩ := a.execution
  have start := paid.pc
  rw [save_size,first.pc] at start
  have sub : saveSet ⊆ area J 0 J.k := by
    intro l hl
    rw [saveSet,mem_rg] at hl
    exact low_area (by omega) (by omega)
  have before := (Route.charged paid).mono (show J.pc ≤ s.pc by omega)
    (show v.pc ≤ J.pc+565 by rw [first.pc]; omega) sub
  have middle := path_route path (i := 0) (by rw [List.length_replicate]; exact first)
  rw [List.length_replicate] at middle
  have ctrl : ({256} : Finset ℕ) ⊆ area J 0 J.k :=
    Finset.singleton_subset_iff.mpr (low_area (by decide) le_rfl)
  have after := (Route.returning off.path off.start.code).mono
    (show J.pc ≤ w.state.pc by rw [off.start.pc]; omega)
    (show y.state.pc ≤ J.pc+565 by rw [off.path.pc,loop_size,off.start.pc]) ctrl
  rw [ticks]
  exact before.seq (middle.seq after)

theorem Complete.route (a : Complete J P s y) :
    Route P J.pc J.limit (area J 0 J.k) s y.state y.ticks := by
  obtain ⟨x,hist,res,_,scan,ticks,_⟩ := a.path
  have sub : scanSet ⊆ area J 0 J.k := fun _ h =>
    low_area (by have := (scan_low h).1; omega) (scan_low h).2
  rw [ticks]
  exact (hist.route.mono le_rfl (by rw [Job.limit]; omega) (Finset.Subset.refl _)).seq
    ((Route.charged scan.paid).mono (by rw [res.pc]; omega) a.pc.le sub)

#print axioms Round.route
#print axioms path_route
#print axioms History.route
#print axioms Complete.route

end CVPRelease.LeafBatch
