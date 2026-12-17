import ExactCVP.ReleaseLeafBatchDraws

/-! One physical segment with a product law for tapes and its output marginal. -/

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

open EndLeaf (Sample)

/-- Project the actual tape sequence. Only the mathematical label
changes, and memory, time, peak, PC and stopping ticks are identical. -/
def project (q : Request d r D c) :=
  label (List.map (q.reader.read q.M))

structure TapeHistory (J : Job d r D c) (P : Program) (s : State)
    (x : Exit (List (Sample J.q))) : Prop where
  path : ∃ y z, Paid J P (block saveOps) s y 10 saveSet ∧ Head J P 0 J.k y ∧
    Traverse.Path (draws J P) (List.replicate J.k ()) y z ∧
    Leave J P J.k z.state x.state ∧ x.value = z.value ∧ x.ticks = 10 + (z.ticks+3)

variable {x : Exit (List (Sample J.q))} {τ : PMF (Exit (List (Sample J.q)))}

theorem TapeHistory.output (h : TapeHistory J P s x) : History J P s (project J.q x) := by
  obtain ⟨y,z,paid,first,path,off,val,ticks⟩ := h.path
  exact ⟨y,_,paid,first,draw_path path,off,congrArg (List.map (J.q.reader.read J.q.M)) val,ticks⟩

/-- The tape law follows by binding conditional writer executions at
the *same* site. No distribution of entry scratch is stipulated. -/
theorem tape_batch (b : J.Valid) (h : J.Input s.mem) (pc : s.pc = J.pc)
    (live : s.halted = false) (code : At P s.pc (fragment ctl (lowered text) s.pc)) :
    ∃ τ : PMF (Exit (List (Sample J.q))), Segment P s J.ticks τ ∧
      τ.map Exit.value = tapeProduct J.q J.k ∧ ∀ x ∈ τ.support, TapeHistory J P s x := by
  obtain ⟨y,paid,first⟩ := enter b.layout h pc live code
  have ready : (draws J P).ready (List.replicate J.k ()) y :=
    ⟨0,by rw [List.length_replicate]; exact first⟩
  obtain ⟨μ,e⟩ := Traverse.walk (draw_step b P) ready
  have seg : Segment P y (J.k*J.roundTicks) μ := by
    have r := e.segment
    rw [List.length_replicate] at r
    exact r
  obtain ⟨ν,done,dist,post⟩ := append_fixed (n := 3) seg
    (fun x z => Leave J P J.k x.state z) (by
      intro x hx
      obtain ⟨i,last⟩ : ∃ i, Head J P i 0 x.state := (e.valid x hx).at_end ready
      have hi : i = J.k := last.ready.total
      subst i
      obtain ⟨z,off⟩ := leave b.layout last
      exact ⟨z,off.span.run,off⟩)
  refine ⟨_,done.prepend paid.returned,?_,?_⟩
  · rw [PMF.map_comp]
    exact dist.trans e.law
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    obtain ⟨z,hz,off,ticks,val⟩ := post v hv
    exact ⟨y,z,paid,first,e.valid z hz,off,val,congrArg (10+·) ticks⟩

structure Coupled (J : Job d r D c) (P : Program) (s : State)
    (τ : PMF (Exit (List (Sample J.q)))) : Prop where
  segment : Segment P s J.fullTicks τ
  independent : τ.map Exit.value = tapeProduct J.q J.k
  recorded : ∀ x ∈ τ.support, ∃ y, TapeHistory J P s y ∧
    y.state ∈ (run P y.ticks s).support ∧
    Scan J P ((project J.q y).value.flatMap vw) y.state x.state ∧
    x.ticks = y.ticks+J.loadTicks ∧ x.value = y.value

theorem coupled (b : J.Valid) (h : J.Input s.mem) (pc : s.pc = J.pc) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered fullText) s.pc)) :
    ∃ τ, Coupled J P s τ := by
  obtain ⟨μ,seg,dist,paths⟩ := tape_batch b h pc live code.first
  obtain ⟨τ,all,law,post⟩ := append_fixed (n := J.loadTicks) seg
    (fun y z => Scan J P ((project J.q y).value.flatMap vw) y.state z) (by
      intro y hy
      have res := (paths y hy).output.result b.layout
      have site : At P (project J.q y).state.pc
          (fragment ctl (lowered scanText) (project J.q y).state.pc) := by
        rw [res.pc,← pc,← text_size]
        exact code.second
      obtain ⟨z,a⟩ := consume b.layout res site
      exact ⟨z,a.paid.returned,a⟩)
  refine ⟨τ,all,law.trans dist,?_⟩
  intro x hx
  obtain ⟨y,hy,a,time,val⟩ := post x hx
  exact ⟨y,paths y hy,seg.physical _ hy,a,time,val⟩

theorem Coupled.complete (a : Coupled J P s τ) (b : J.Layout) (hx : x ∈ τ.support) :
    Complete J P s (project J.q x) := by
  obtain ⟨y,hist,mem,scan,ticks,val⟩ := a.recorded x hx
  have res := hist.output.result b
  have value : (project J.q x).value = (project J.q y).value :=
    congrArg (List.map (J.q.reader.read J.q.M)) val
  have sub : scanSet ⊆ area J 0 J.k := fun _ h =>
    low_area (by have := (scan_low h).1; omega) (scan_low h).2
  refine ⟨⟨project J.q y,hist.output,res,mem,value.symm ▸ scan,ticks,value⟩,?_,
    scan.paid.live,scan.keep b res.ready,value ▸ res.length,?_,
    res.frame.trans (scan.paid.frame.mono sub),?_⟩
  · change x.state.pc = _
    rw [scan.paid.pc,scan_size,show y.state.pc = J.pc+565 from res.pc,Job.limit]
  · rw [value]
    exact res.data.frame b fun l hi => scan.paid.frame l (fun h => hi.not_ge (scan_low h).2)
  · exact scan.paid.cost.trans ((Nat.add_le_add_right res.clock _).trans (Nat.add_assoc ..).le)

theorem Coupled.output (a : Coupled J P s τ) (b : J.Layout) :
    Execution J P s (τ.map (project J.q)) := by
  refine ⟨a.segment.map (List.map (J.q.reader.read J.q.M)),?_,?_⟩
  · rw [← image_law,← a.independent,PMF.map_comp,PMF.map_comp]
    rfl
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact a.complete b hx

theorem Coupled.memory (a : Coupled J P s τ) (b : J.Layout) :
    τ.map (fun y => read (15*d+r) y.state.mem) = joint J.q J.k ∧
    τ.map (fun y => flat y.state.mem) = (joint J.q J.k).map (List.flatMap vw) := by
  have laws := (a.output b).law
  rw [PMF.map_comp,PMF.map_comp] at laws
  exact laws

/-- Support includes every sequence of tapes, in the specified order. -/
theorem tapes_supported (q : Request d r D c) (ts : List (Sample q)) :
    ts ∈ (tapeProduct q ts.length).support := by
  induction ts with
  | nil =>
    change [] ∈ (PMF.pure ([] : List (Sample q))).support
    exact (PMF.mem_support_pure_iff ..).mpr rfl
  | cons t ts ih =>
    unfold tapeProduct
    rw [List.length_cons,List.replicate_succ,List.mapM_cons]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨t,TapeRAM.tapeLaw_mem t,
      (PMF.mem_support_map_iff ..).mpr ⟨ts,ih,rfl⟩⟩

theorem Coupled.realize (a : Coupled J P s τ) (ts : List (Sample J.q)) (len : ts.length = J.k) :
    ∃ x ∈ τ.support, x.value = ts := by
  have hit := tapes_supported J.q ts
  rw [len,← a.independent] at hit
  exact (PMF.mem_support_map_iff ..).mp hit

#print axioms tape_batch
#print axioms coupled
#print axioms Coupled.output
#print axioms Coupled.memory
#print axioms Coupled.realize

end CVPRelease.LeafBatch
