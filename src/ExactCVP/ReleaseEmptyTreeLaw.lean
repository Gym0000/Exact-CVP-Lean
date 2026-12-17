import ExactCVP.ReleaseEmptyTreeStage

/-! # The joint distribution as a marginal of the returned memory -/

namespace CVPRelease.EmptyTree
open LinftySVP.Algorithm (Memory Program State run run_add bits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP CVP.BinaryFiber CVP.IntegerAveraging
open FlagImage (Stage Local)
open CVPRelease.Flow (Exit Segment)
open Guest (Clean)

open GDD.Prob (iidList)

namespace Args
variable (a : Args)

noncomputable def gather (M : a.Matrix) (rs : List ℕ) : List (Vec a.n) :=
  SplitPaths.collect M a.j a.B (ZeroMarks.zeros a.n a.u) rs

noncomputable def joint :=
  (Poisson.uniform a.Matrix).bind fun M =>
    (SplitPaths.routeWords a.j a.u).map fun rs => (M,rs,a.gather M rs)

noncomputable def rootLaw :=
  (Poisson.uniform a.Matrix).bind fun M =>
    (SplitPaths.routeWords a.j a.u).map (a.gather M)

theorem route_iid : SplitPaths.routeWords a.j a.u =
    (iidList (Poisson.routed (2^(Front.groupBits a.j)) (PMF.pure ()) a.j) a.u).map
      (List.map RouteWord.route) := by
  rw [← SplitPaths.routeLaw_eq,SplitPaths.routeLaw,PMF.map_comp]
  rfl

theorem label_law :
    a.law.map (fun x => (x.1,a.paths x.2,a.roots x)) = a.joint := by
  rw [law,PMF.map_bind,joint]
  apply congrArg (Poisson.uniform a.Matrix).bind
  funext M
  rw [PMF.map_comp,SplitPaths.routeWords,PMF.map_comp]
  apply congrArg (Poisson.uniform a.Tape).map
  funext t
  exact Prod.ext rfl (Prod.ext rfl (a.collect (M,t)))

theorem roots_law : a.law.map a.roots = a.rootLaw := by
  rw [law,PMF.map_bind,rootLaw]
  apply congrArg (Poisson.uniform a.Matrix).bind
  funext M
  rw [PMF.map_comp,SplitPaths.routeWords,PMF.map_comp]
  exact congrArg (Poisson.uniform a.Tape).map (funext fun t => a.collect (M,t))

theorem tree_law (M : a.Matrix) :
    TreeLaw.law (a.batch M) = (SplitPaths.routeWords a.j a.u).map (a.gather M) := by
  unfold TreeLaw.law
  erw [a.marks M]
  rfl

/-- The semantic series reader on the empty list costs zero tickets.
This specialization imposes no reader availability on the machine. -/
theorem series {D c : ℕ} (A : Spec.Basis D a.n) (hk : c ≤ a.n) (t : Fin D → ℚ)
    (Q : ℚ) (orig i J : ℕ) :
    let reader := SeriesRows.prepare A hk t Q orig i J []
    reader.count = 0 ∧
    a.rootLaw = (Poisson.uniform a.Matrix).bind fun M =>
      (iidList ((Poisson.uniform (Front.Bits reader.count)).map (reader.read M)) a.u).bind
        fun xs => (SplitPaths.routeWords a.j a.u).map (SplitPaths.collect M a.j a.B xs) := by
  intro reader
  refine ⟨rfl,?_⟩
  unfold rootLaw
  apply congrArg (Poisson.uniform a.Matrix).bind
  funext M
  have e := (ZeroMarks.empty_series A hk t Q orig i J M a.u).2.2
  rw [← e,PMF.pure_bind]
  rfl

theorem trial {D c : ℕ} (A : Spec.Basis D a.n) (hk : c ≤ a.n) (t : Fin D → ℚ)
    (Q : ℚ) (orig i J b w : ℕ) (rows : a.u = Front.arrivals a.n a.d w)
    (cap : a.B = Front.cap b a.d w) :
    let reader := SeriesRows.prepare A hk t Q orig i J []
    a.rootLaw = (Front.trial (Front.groups a.j) a.j w reader.read).map
      (SplitPaths.finish a.j b w) := by
  intro reader
  rw [SplitPaths.single,(a.series A hk t Q orig i J).2,rows,cap]
  rfl

end Args

variable {a : Args} {z : a.Label → State} {k : a.Label → ℕ} {xs : List (Vec a.n)}

/-- All these observations refer to the same branch, with multiplicity
retained even when the stride is zero. -/
structure Law (a : Args) (μ : PMF (Exit a.Label)) : Prop where
  tape : μ.map (fun y => decode a y.state.mem) = a.law
  joint : μ.map (fun y => observe a y.state.mem) = a.joint
  roots : μ.map (fun y => PeelRAM.readback a.n y.state.mem) = a.rootLaw
  possible : ∀ y ∈ μ.support, decode a y.state.mem = y.value ∧
    readPaths a y.state.mem = a.paths y.value.2 ∧
    PeelRAM.readback a.n y.state.mem = a.gather y.value.1 (readPaths a y.state.mem)

theorem law (data : ∀ x, Data a x (z x).mem) (k : a.Label → ℕ) :
    Law a (exits a z k) := by
  constructor
  · rw [exits,PMF.map_comp]
    exact (congrArg a.law.map (show (fun y : Exit a.Label => decode a y.state.mem) ∘
      (fun x => Exit.mk x (z x) (a.fixed+k x)) = id from
      funext fun x => (data x).label)).trans (PMF.map_id _)
  · rw [exits,PMF.map_comp,← a.label_law]
    apply congrArg a.law.map
    funext x
    rw [Function.comp_apply]
    exact (data x).observed.trans (Prod.ext rfl (Prod.ext rfl (a.collect x).symm))
  · rw [exits,PMF.map_comp,← a.roots_law]
    exact congrArg a.law.map (funext fun x => (data x).roots)
  · intro y hy
    obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    refine ⟨(data x).label,(data x).paths,?_⟩
    change PeelRAM.readback a.n (z x).mem = a.gather x.1 (readPaths a (z x).mem)
    rw [(data x).paths,(data x).roots]
    exact a.collect x

theorem append_law (ctrl : ∀ x, AppendRoots.Controller a.base (a.left-1) (xs++a.roots x)
    (z x).mem) (k : a.Label → ℕ) :
    (exits a z k).map (fun y => AppendRoots.readback a.n y.state.mem) =
      a.rootLaw.map (xs ++ ·) := by
  rw [exits,PMF.map_comp,← a.roots_law,PMF.map_comp]
  exact congrArg a.law.map (funext fun x => (ctrl x).read)

variable {P : Program} {s : State} {v : a.Matrix → State}
  {out final copied ret : a.Label → State} {delay : a.Label → ℕ}

theorem Execution.law (r : Execution P s a v out final delay) :
    Law a (exits a final delay) := EmptyTree.law r.data _

theorem Appended.law (r : Appended P s a xs v out final copied delay) :
    Law a (exits a copied (copyDelay a delay)) := EmptyTree.law (fun x => (r.result x).data) _

theorem Physical.law (r : Physical P s a xs v out final copied ret delay) :
    Law a (exits a ret (duration a delay)) := EmptyTree.law (fun x => (r.returned x).data) _

theorem Physical.concat (r : Physical P s a xs v out final copied ret delay) :
    (exits a ret (duration a delay)).map (fun y => AppendRoots.readback a.n y.state.mem) =
      a.rootLaw.map (xs ++ ·) := append_law (fun x => (r.returned x).controller) _

#print axioms Args.series
#print axioms Args.trial
#print axioms Args.route_iid
#print axioms Args.tree_law
#print axioms Physical.law
#print axioms Physical.concat
end CVPRelease.EmptyTree
