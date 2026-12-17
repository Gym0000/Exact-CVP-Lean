import ExactCVP.ReleaseTreeEdgeCost

/-! # The joint stopping law at the live return

The continuation law is pointwise in the *whole* producer exit. In
particular its route distribution is independent of both the marks
and the timing and memory left by their generation.
-/

noncomputable section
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

open GDD.Prob (iidList)

structure Sample (n : ℕ) where
  marks : List (Row n)
  paths : List ℕ
  output : List (Row n)

def observe (J : Job d r D c) (a : Args) (xs : List (Row (15*d+r))) (rs : List ℕ) :
    Sample (15*d+r) :=
  ⟨xs,rs,SplitPaths.collect J.q.M a.j a.B xs rs⟩

def markLaw (J : Job d r D c) :=
  iidList ((CVP.Poisson.uniform (Front.Bits J.q.reader.count)).map (J.q.reader.read J.q.M)) J.k

def conditional (J : Job d r D c) (a : Args) (xs : List (Row (15*d+r))) :=
  (SplitPaths.routeWords a.j J.k).map (observe J a xs)

def jointLaw (J : Job d r D c) (a : Args) :=
  (markLaw J).bind (conditional J a)

def law (J : Job d r D c) (a : Args) :=
  (markLaw J).bind fun xs => (SplitPaths.routeWords a.j J.k).map
    (SplitPaths.collect J.q.M a.j a.B xs)

theorem output_law (J : Job d r D c) (a : Args) :
    (jointLaw J a).map Sample.output = law J a := by
  simp only [jointLaw,conditional,law,PMF.map_bind,PMF.map_comp]
  rfl

def label (b : RouteBatch.Batch) (t : b.Tape) : Sample b.n :=
  ⟨List.ofFn b.X,SplitPaths.paths b.l b.j b.u t,b.result t⟩

variable {a : Args} {xs : List (Row (15*d+r))} {m v : Memory}
variable {x : Exit (List (Row (15*d+r)))} {μ : PMF (Exit (List (Row (15*d+r))))}
variable {y : Exit (Sample (15*d+r))} {ν : PMF (Exit (Sample (15*d+r)))}

theorem label_eq (t : (batch J a xs).Tape) :
    label (batch J a xs) t =
      observe J a xs (SplitPaths.paths (Front.groupBits a.j) a.j xs.length t) := by
  rw [label,TreeLaw.result_eq]
  simp only [batch,List.ofFn_get]
  rfl

theorem conditional_eq (len : xs.length = J.k) :
    (CVP.Poisson.uniform (batch J a xs).Tape).map (label (batch J a xs)) =
      conditional J a xs := by
  rw [conditional,← len,SplitPaths.routeWords,PMF.map_comp]
  exact congrArg (fun f => PMF.map f (CVP.Poisson.uniform (batch J a xs).Tape))
    (funext fun t => label_eq t)

/-- The deterministic adapter and both physical continuations at its exit. -/
structure Follow (J : Job d r D c) (a : Args) (P : Program)
    (x : Exit (List (Row (15*d+r)))) (ν : PMF (Exit (Sample (15*d+r)))) : Prop where
  segment : Segment P x.state (11+routeTicks J a) ν
  distribution : ν.map Exit.value = conditional J a x.value
  actual : ∃ z, Link J a P x z ∧ At P z.pc (RouteBatch.onlineCode z.pc) ∧
    ∃ out final dur, RouteBatch.Online P z (batch J a x.value) out final dur ∧
      ν = (RouteBatch.onlineExits (batch J a x.value) final dur).map
        (fun v => ⟨label (batch J a x.value) v.value,v.state,11+v.ticks⟩)

theorem follow (b : J.Layout) (g : Layout J a) (input : Input J a s.mem)
    (e : LeafBatch.Batch J P s μ) (hx : x ∈ μ.support)
    (code : At P J.pc (image J.pc)) : ∃ ν, Follow J a P x ν := by
  obtain ⟨_,here,there,_⟩ := sites code
  obtain ⟨v,l⟩ := link b g input e hx here
  rw [← l.pc] at there
  obtain ⟨out,final,dur,call⟩ := RouteBatch.online_placed l.valid l.input l.paid.live there
  have len := ((e.path x hx).result b).length
  have seg := ((call.segment.weaken (route_bound (a := a) len).1).map
    (label (batch J a x.value))).prepend l.paid.returned
  refine ⟨_,seg,?_,v,l,there,out,final,dur,call,?_⟩
  · erw [PMF.map_comp,PMF.map_comp,RouteBatch.onlineExits,PMF.map_comp]
    exact conditional_eq len
  · rw [PMF.map_comp]; rfl

/-- A supported exit remembers all three sites along one history. -/
inductive Branch (J : Job d r D c) (a : Args) (P : Program) (s : State) :
    Exit (Sample (15*d+r)) → Prop where
  | done {x : Exit (List (Row (15*d+r)))} {z : State}
      {out final : (batch J a x.value).Tape → State} {dur : (batch J a x.value).Tape → ℕ}
      (history : LeafBatch.History J P s x)
      (physical : x.state ∈ (run P x.ticks s).support)
      (l : Link J a P x z)
      (site : At P z.pc (RouteBatch.onlineCode z.pc))
      (call : RouteBatch.Online P z (batch J a x.value) out final dur)
      (t : (batch J a x.value).Tape) :
      Branch J a P s ⟨label (batch J a x.value) t,final t,
        x.ticks+(11+(RouteBatch.ticks (batch J a x.value)+dur t))⟩

/-- The producer PMF and the per-exit continuation PMFs are retained,
along with the equality of their sequence to the delivered PMF. -/
structure Execution (J : Job d r D c) (a : Args) (P : Program) (s : State)
    (ν : PMF (Exit (Sample (15*d+r)))) : Prop where
  segment : Segment P s (ticks J a) ν
  distribution : ν.map Exit.value = jointLaw J a
  joined : ∃ μ f, LeafBatch.Batch J P s μ ∧
    (∀ x ∈ μ.support, Follow J a P x (f x)) ∧ ν = Flow.sequence μ f

theorem Execution.branch (e : Execution J a P s ν) (hy : y ∈ ν.support) :
    Branch J a P s y := by
  obtain ⟨μ,f,first,next,rfl⟩ := e.joined
  obtain ⟨x,hx,tail⟩ := (PMF.mem_support_bind_iff ..).mp hy
  obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp tail
  obtain ⟨z,l,site,out,final,dur,call,eq⟩ := (next x hx).actual
  rw [eq] at hv
  obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hv
  obtain ⟨t,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hw
  exact .done (first.path _ hx) (first.segment.physical _ hx) l site call t

/-- The input distribution here can be any certified execution of the
producer in this very host. No second copy of its experiment is run. -/
theorem join (b : J.Layout) (g : Layout J a) (input : Input J a s.mem)
    (e : LeafBatch.Batch J P s μ) (code : At P J.pc (image J.pc)) :
    ∃ ν, Execution J a P s ν := by
  obtain ⟨f,next⟩ := Adaptive.select_on μ (Follow J a P)
    (fun _ hx => follow b g input e hx code)
  refine ⟨_,e.segment.seq (ν := f) (fun x hx => (next x hx).segment),?_,μ,f,e,next,rfl⟩
  have marks : μ.map Exit.value = markLaw J := e.distribution.trans (TreeLaw.marks _ _)
  rw [Flow.marginal,jointLaw,← marks,PMF.bind_map]
  exact Flow.bind_on fun x hx => (next x hx).distribution

theorem placed (b : J.Valid) (g : Layout J a) (input : Input J a s.mem)
    (pc : s.pc = J.pc) (live : s.halted = false) (code : At P s.pc (image s.pc)) :
    ∃ ν, Execution J a P s ν := by
  obtain ⟨μ,e,_⟩ := LeafBatch.producer b input.leaf pc live (sites code).1
  rw [pc] at code
  exact join b.layout g input e code

#print axioms output_law
#print axioms label_eq
#print axioms conditional_eq
#print axioms follow
#print axioms Execution.branch
#print axioms join
#print axioms placed

end CVPRelease.TreeEdge
