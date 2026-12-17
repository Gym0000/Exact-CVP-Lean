import ExactCVP.ReleaseTreeTailRateBridge

/-!
# The installed tail with arbitrary old scratch contents

The execution returns a live controller and preserves the memory beyond
its new frontier. The collector uses the original fixed text and the
library window of its actual run. Its duration depends on the realized
number of roots and includes the zero-word case.
-/

namespace CVPRelease.TreeTailRate

open LinftySVP.Algorithm (State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.IntegerAveraging (Vec)
open LeafBatch (Job)
open FlagImage (Stage)
open CVPRelease.Flow (Exit)
open ForestLoop (cursor)

variable {d r D c b left : ℕ} {J : Job d r D c} {a : TreeEdge.Args} {P : Program}
    {s : State} {xs : List (Vec (15*d+r))} {x : Exit (List (Vec (15*d+r)))}

/-- Enough of the return to make the next call, with preservation of
the old tail recorded in `kept`. -/
structure TailPost (J : Job d r D c) (a : TreeEdge.Args) (xs : List (Vec (15*d+r)))
    (left : ℕ) (s : State) (ys : List (Vec (15*d+r))) (z : State) : Prop where
  pc : z.pc = s.pc+1637
  live : z.halted = false
  next : TreeAppend.Next J a z.mem
  ptr : z.mem 113 = (cursor z : ℤ)
  control : AppendRoots.Controller a.acc left (xs++ys) z.mem
  kept : TreeAppend.Kept J a xs ys.length (cursor z) s.mem z.mem
  capacity : ys.length ≤ a.B
  low : J.stop ≤ cursor z
  high : cursor z ≤ TreeEdge.ceiling J a

theorem tail_post (path : TreeAppend.Path J a xs left P s x)
    (lay : J.Layout) (space : TreeEdge.Layout J a)
    (res : TreeAppend.Reserve J a xs left s.mem) (pc : s.pc = J.pc) :
    TailPost J a xs left s x.value x.state := by
  obtain ⟨cap,lo,hi⟩ := path.bounds lay
  have kept := TreeAppend.keep lay res cap lo (TreeEdge.route_frame (path.route lay space pc))
  cases path with
  | @done v z y start branch last =>
    obtain ⟨w,copy,post⟩ := last.steps
    have saved := TreeAppend.restore_sources lay start branch copy
    have mid : v.pc = (TreeAppend.inner J).pc := start.move.next.trans (by rw [pc]; rfl)
    have entry : v.pc = s.pc+2 := start.move.next
    have edge : y.state.pc = v.pc+1608 := (branch.ret (TreeAppend.inner_layout lay)
      (TreeAppend.inner_matrix space) start.input.raw mid).pc
    have copied := copy.pc
    have done : z.pc = w.pc+7 := post.move.next
    have ptr : cursor z = (z.mem 115).toNat := by rw [cursor,post.next.ptr]
    refine ⟨show z.pc = s.pc+1637 by omega,post.move.live,post.next,?_,
      post.controller copy.appended.controller,?_,cap,?_,?_⟩
    · rw [ptr, post.next.ptr, post.free]
      exact saved.ptr
    · rw [ptr]; exact kept
    · rw [ptr]; exact lo
    · rw [ptr]; exact hi

theorem tail_stage (valid : J.Valid) (space : TreeEdge.Layout J a)
    (input : TreeEdge.Input J a s.mem) (res : TreeAppend.Reserve J a xs left s.mem)
    (pc : s.pc = J.pc) (live : s.halted = false) (site : At P s.pc (TreeAppend.image s.pc)) :
    ∃ μ, TreeAppend.Execution J a xs left P s μ ∧
      Stage P s (TreeAppend.budget J a) (TreeEdge.law J a) (TailPost J a xs left s) μ := by
  obtain ⟨μ,e⟩ := TreeAppend.placed valid space input res pc live site
  have pay := TreeAppend.linear J a
  refine ⟨μ,e,e.segment.weaken ((Nat.le_add_right ..).trans pay),e.law,?_⟩
  intro y hy
  have path := e.path hy
  have out := tail_post path valid.layout space res pc
  exact ⟨out,(path.time valid.layout).trans (Nat.add_le_add_left
    ((TreeAppend.price_mono out.capacity).trans ((Nat.le_add_left ..).trans pay)) _)⟩

/-- The collector is a real library run between the edge and publication.
The initial state and the two endpoints belong to the same path. -/
def Collector (J : Job d r D c) (a : TreeEdge.Args) (xs : List (Vec (15*d+r)))
    (left : ℕ) (P : Program) (s : State) (x : Exit (List (Vec (15*d+r)))) : Prop :=
  let n := 15*d+r
  let len := x.value.length*n
  let E := AppendRoots.writes (AppendRoots.cursor a.acc xs) len
  let k := 8*len+13
  ∃ v y w, TreeAppend.Saved J a P s v ∧ TreeEdge.Branch (TreeAppend.inner J) a P v y ∧
    y.value.output = x.value ∧ TreeAppend.Copy J a xs left x.value P y.state w ∧
    TreeAppend.Published J a P w x.state ∧ At P y.state.pc (AppendRoots.code y.state.pc) ∧
    (∃ W, Runs W AppendRoots.program y.state.mem k E
      (fun m => m = w.mem ∧ AppendRoots.Controller a.acc left (xs++x.value) m)) ∧
    PrefixIn AppendRoots.program y.state.mem k E ∧ SameOutside E y.state.mem w.mem ∧
    run P k y.state = PMF.pure w ∧ x.ticks = 2+(y.ticks+(k+7))

theorem collector_run (path : TreeAppend.Path J a xs left P s x)
    (lay : J.Layout) (space : TreeEdge.Layout J a) (pc : s.pc = J.pc)
    (site : At P s.pc (TreeAppend.image s.pc)) : Collector J a xs left P s x := by
  obtain ⟨v,y,w,start,_,_,_,edge,out,copy,pub,_,_,_,_,_,ticks⟩ := path.calls
  have mid : v.pc = (TreeAppend.inner J).pc := start.move.next.trans (by rw [pc]; rfl)
  have entry : v.pc = s.pc+2 := start.move.next
  have ypc : y.state.pc = s.pc+1610 := (edge.ret (TreeAppend.inner_layout lay)
    (TreeAppend.inner_matrix space) start.input.raw mid).pc.trans (by rw [entry])
  obtain ⟨runs,pre,_,frame,_⟩ := copy.calls
  rw [TreeAppend.copy_formula] at runs pre
  refine ⟨v,y,w,start,edge,out,copy,pub,?_,runs,pre,frame,?_,ticks⟩
  · rw [ypc]; exact (TreeAppend.sites site).2.2.1
  · rw [← TreeAppend.copy_formula]; exact copy.returned

/-- Live execution at any placement. The joint charge bounds fuel plus
elapsed time, and `Accounting` identifies the fetched instruction costs. -/
theorem placed_tail (h : TailInputs J a b) (valid : J.Valid) (space : TreeEdge.Layout J a)
    (input : TreeEdge.Input J a s.mem) (res : TreeAppend.Reserve J a xs left s.mem)
    (pc : s.pc = J.pc) (live : s.halted = false) (site : At P s.pc (TreeAppend.image s.pc)) :
    PrefixIn TreeAppend.program s.mem (TreeAppend.common J a) (TreeAppend.arena J a xs) ∧
    ∃ μ, Stage P s ((J.k+a.B+1)*poly b) (TreeEdge.law J a) (TailPost J a xs left s) μ ∧
      ∀ y ∈ μ.support, Collector J a xs left P s y ∧
        TreeAppend.Accounting J a xs P s y ∧
        SameOutside (TreeAppend.writes J a xs y.value.length (cursor y.state)) s.mem y.state.mem ∧
        y.ticks + (y.state.time-s.time) ≤ (J.k+a.B+1)*poly b := by
  obtain ⟨μ,e,stage⟩ := tail_stage valid space input res pc live site
  refine ⟨TreeAppend.prefixIn valid space input res,μ,SearchFork.weaken stage (budget_le h),?_⟩
  intro y hy
  have path := e.path hy
  exact ⟨collector_run path valid.layout space pc site,path.account valid.layout space res pc,
    (stage.post y hy).1.kept.frame,(e.charge valid.layout hy).2.trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (width_le h) 21)))⟩

#print axioms TreeAppend.program
#print axioms AppendRoots.program
#print axioms tail_post
#print axioms tail_stage
#print axioms collector_run
#print axioms placed_tail

end CVPRelease.TreeTailRate
