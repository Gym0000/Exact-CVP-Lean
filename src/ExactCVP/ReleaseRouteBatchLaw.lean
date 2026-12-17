import ExactCVP.ReleaseRouteBatchRun

/-! # Joint return law and observation of the physical path vector -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.RouteBatch
open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.PairStream
open Edge (ExactRun)

variable {P : Image} {s : CPU} {a : Batch} {out : a.Tape → CPU}

/-- The intended distribution, with no mark bits or mark randomness. -/
noncomputable def routeLaw (a : Batch) : PMF (List ℕ) :=
  ((CVP.Poisson.uniform (Front.Bits (Front.recordBits 0 (Front.groupBits a.j) a.j*a.u))).map
    (Front.readList (Front.readRecord (Front.groupBits a.j) (fun _ : Front.Bits 0 => ()) a.j)
      a.u)).map (List.map RouteWord.route)

theorem uniform_eq (a : Batch) :
    TapeRAM.tapeLaw a.len = CVP.Poisson.uniform a.Tape := rfl

theorem Physical.law (r : Physical P s a out) :
    execute P (ticks a) s = (CVP.Poisson.uniform a.Tape).map out :=
  r.call.law

theorem Physical.segment (r : Physical P s a out) :
    Flow.Segment P s (ticks a) (TapeRAM.exits (CVP.Poisson.uniform a.Tape) out (ticks a)) :=
  r.call.segment

theorem Physical.readback_law (r : Physical P s a out) :
    (execute P (ticks a) s).map (fun z => readback z.mem) = routeLaw a := by
  rw [r.law, PMF.map_comp, routeLaw, PMF.map_comp]
  apply congrArg (CVP.Poisson.uniform a.Tape).map
  exact funext fun t => (r.handoff t).read

/-- Both observations are made on the final CPU. In particular this
identifies the joint law, including the correspondence with tape order. -/
theorem Physical.joint (r : Physical P s a out) :
    (execute P (ticks a) s).map (fun z => (Draw.observe a.p a.len z, readback z.mem)) =
      (CVP.Poisson.uniform a.Tape).map (fun t => (t,(a.records t).map RouteWord.route)) := by
  rw [r.law, PMF.map_comp]
  apply congrArg (CVP.Poisson.uniform a.Tape).map
  funext t
  refine Prod.ext ?_ (r.handoff t).read
  change Draw.observe a.p a.len (out t) = t
  funext i
  rw [Draw.observe, (r.handoff t).tape i]
  cases t i <;> decide

/-- Give any physical segment a different observation while preserving
its entire execution, stopping times and continuation law. -/
theorem observe_segment {α β : Type} {bound : ℕ} {μ : PMF (Flow.Exit α)}
    (r : Flow.Segment P s bound μ) (f : Flow.Exit α → β) :
    Flow.Segment P s bound (μ.map fun x => Flow.Exit.mk (f x) x.state x.ticks) := by
  constructor
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    exact r.bounded y hy
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    exact r.physical y hy
  · intro n hn
    rw [PMF.bind_map]
    exact r.resume n hn

noncomputable def routeExits (a : Batch) (out : a.Tape → CPU) : PMF (Flow.Exit (List ℕ)) :=
  (CVP.Poisson.uniform a.Tape).map fun t =>
    ⟨(a.records t).map RouteWord.route,out t,ticks a⟩

theorem Physical.route_segment (r : Physical P s a out) :
    Flow.Segment P s (ticks a) (routeExits a out) := by
  have seg := observe_segment r.segment (fun x => (a.records x.value).map RouteWord.route)
  rw [TapeRAM.exits, PMF.map_comp] at seg
  exact seg

theorem route_marginal (a : Batch) (out : a.Tape → CPU) :
    (routeExits a out).map Flow.Exit.value = routeLaw a := by
  rw [routeExits, routeLaw, PMF.map_comp, PMF.map_comp]
  rfl

theorem Physical.resume (r : Physical P s a out) (fuel : ℕ) :
    execute P (ticks a+fuel) s =
      (CVP.Poisson.uniform a.Tape).bind fun t => execute P fuel (out t) :=
  r.call.resume fuel

/-- Direct pointwise theorem for any fixed entry memory. -/
theorem readback_law (h : Valid a) (e : Input a s.mem) (live : s.halted = false)
    (installed : At P s.pc (code s.pc)) :
    (execute P (ticks a) s).map (fun z => readback z.mem) =
      ((CVP.Poisson.uniform _).map
        (Front.readList (Front.readRecord (Front.groupBits a.j)
          (fun _ : Front.Bits 0 => ()) a.j) a.u)).map (List.map RouteWord.route) := by
  obtain ⟨_,r⟩ := placed h e live installed
  exact r.readback_law

#print axioms uniform_eq
#print axioms Physical.law
#print axioms Physical.readback_law
#print axioms observe_segment
#print axioms Physical.resume
#print axioms Physical.segment
#print axioms Physical.joint
#print axioms Physical.route_segment
#print axioms route_marginal
#print axioms readback_law

end CVPRelease.RouteBatch
