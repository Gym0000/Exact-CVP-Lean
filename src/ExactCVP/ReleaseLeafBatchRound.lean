import ExactCVP.ReleaseLeafBatchControl

/-! One probabilistic iteration in the caller, including the back edge. -/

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

/-- Append a deterministic suffix of known length to every supported
return. End states are selected from proofs of actual deterministic runs. -/
theorem append_fixed {α : Type} {μ : PMF (Exit α)} {B n : ℕ}
    (seg : Segment P s B μ) (post : Exit α → State → Prop)
    (go : ∀ x ∈ μ.support, ∃ z, run P n x.state = PMF.pure z ∧ post x z) :
    ∃ ν : PMF (Exit α), Segment P s (B+n) ν ∧ ν.map Exit.value = μ.map Exit.value ∧
      ∀ y ∈ ν.support, ∃ x ∈ μ.support, post x y.state ∧
        y.ticks = x.ticks+n ∧ y.value = x.value := by
  obtain ⟨out,h⟩ := Adaptive.select_on μ (fun x z => run P n x.state = PMF.pure z ∧ post x z) go
  let f : Exit α → Exit α := fun x => ⟨x.value,out x,x.ticks+n⟩
  refine ⟨μ.map f,⟨?_,?_,?_⟩,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact Nat.add_le_add_right (seg.bounded _ hx) n
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    change out x ∈ (run P (x.ticks+n) s).support
    rw [run_add,PMF.mem_support_bind_iff]
    exact ⟨_,seg.physical _ hx,by rw [(h x hx).1,PMF.mem_support_pure_iff]⟩
  · intro N hn
    rw [seg.resume N (by omega),PMF.bind_map]
    apply CVPRelease.Flow.bind_on
    intro x hx
    have := seg.bounded x hx
    change run P (N-x.ticks) x.state = run P (N-(x.ticks+n)) (out x)
    rw [show N-x.ticks = n+(N-(x.ticks+n)) by omega,run_add,(h x hx).1,PMF.pure_bind]
  · rw [PMF.map_comp]
    rfl
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact ⟨x,hx,(h x hx).2,rfl,rfl⟩

abbrev Row (n : ℕ) := Fin n → ℤ

noncomputable def law (q : Request d r D c) :=
  (TapeRAM.tapeLaw q.reader.count).map (q.reader.read q.M)

/-- Membership includes the actual coin-writing program in the host and
the precise run of the reader from that writer's realized return. -/
inductive Round (J : Job d r D c) (P : Program) (i j : ℕ) (s : State) :
    Exit (Row (15*d+r)) → Prop where
  | made {y z : State} {x : Exit (Row (15*d+r))}
      {ret : EndLeaf.Sample J.q → State} {rev : EndLeaf.Sample J.q → ℕ}
      (test : Guard J P i j s y)
      (fresh : FreshExecution P y J.q J.a J.p (J.ptr i) J.H J.Y ret rev)
      (hit : x ∈ (EndLeaf.exits J.q y (J.ptr i) ret rev).support)
      (back : Back J P i j x.state z) :
      Round J P i j s ⟨x.value,z,1+(x.ticks+13)⟩

variable {x : Exit (Row (15*d+r))}

theorem iteration (b : J.Valid) (h : Head J P i (j+1) s) :
    ∃ μ : PMF (Exit (Row (15*d+r))), Segment P s J.roundTicks μ ∧
      μ.map Exit.value = law J.q ∧ ∀ x ∈ μ.support, Round J P i j s x := by
  obtain ⟨y,g⟩ := guard_on b.layout h
  have input : FreshInput J.q J.a J.p (J.ptr i) y.mem := g.same.symm ▸ h.ready.input
  obtain ⟨ret,rev,e⟩ := EndLeaf.fresh_placed (b.layout.at_ptr i) b.positive b.original
    b.small b.fields input g.live g.code.first
  obtain ⟨seg,dist,post⟩ := e.consumer
  have bound := (J.fresh_bound (show i ≤ J.k by have := h.ready.total; omega)).1
  rw [← g.pc] at bound
  obtain ⟨ν,suffix,obs,tail⟩ := append_fixed (n := 13) (seg.weaken bound)
    (fun x z => Back J P i j x.state z) (by
      intro x hx
      obtain ⟨pc,on,_,_,_,fr,_,_,t,_,_,out⟩ := post x hx
      obtain ⟨z,back⟩ := go_back b.layout g pc on fr out
      exact ⟨z,back.span.run,back⟩)
  refine ⟨_,suffix.prepend g.span.run,?_,?_⟩
  · rw [PMF.map_comp]
    exact obs.trans dist
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    obtain ⟨a,ha,back,ticks,val⟩ := tail w hw
    change Round J P i j s ⟨w.value,w.state,1+w.ticks⟩
    rw [ticks,val]
    exact .made g e ha back

/-- An exposed witness of the literal random tape and its physical cost.
The exit time of the reader may vary with the tape. -/
theorem Round.realization (a : Round J P i j s x) :
    ∃ y ret rev, ∃ t : EndLeaf.Sample J.q,
      Guard J P i j s y ∧ FreshExecution P y J.q J.a J.p (J.ptr i) J.H J.Y ret rev ∧
      x.value = J.q.reader.read J.q.M t ∧
      x.ticks = 1 + (TapeRAM.tapeTicks J.q.reader.count +
        EndLeaf.fuel (J.q.withTape t) (rev t) + 13) ∧
      Back J P i j (ret t) x.state := by
  cases a with
  | made g e hit back =>
    obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hit
    obtain ⟨t,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hw
    obtain ⟨_,_,_,_,out,_⟩ := e.returned t
    exact ⟨_,_,_,t,g,e,funext out.all,rfl,back⟩

theorem Round.ends (a : Round J P i j s x) :
    Head J P i (j+1) s ∧ Head J P (i+1) j x.state := by
  cases a with
  | made g _ _ back => exact ⟨g.start,back.done⟩

theorem back_low {l : ℕ} (hl : l ∈ insert 256 nextSet) : 20 ≤ l ∧ l ≤ 256 := by
  simp only [nextSet,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,mem_rg] at hl
  omega

theorem Round.result (a : Round J P i j s x) :
    SameOutside (area J i 1) s.mem x.state.mem ∧
    WordsAt x.state.mem (J.ptr i) (vw x.value) ∧
    (∀ l, bits (x.value l) ≤ J.W.width) ∧
    x.state.time ≤ s.time+J.roundTime := by
  obtain ⟨y,ret,rev,t,g,e,val,_,back⟩ := a.realization
  obtain ⟨_,_,_,_,out,fr,time,_⟩ := e.returned t
  rw [g.same] at fr
  have sub : insert 256 nextSet ⊆ area J i 1 :=
    fun _ h => low_area (back_low h).1 (back_low h).2
  have keep (l : Fin (15*d+r)) : x.state.mem (J.ptr i+l.val) = (ret t).mem (J.ptr i+l.val) := by
    apply back.frame
    intro h
    have hi : 256 < J.ptr i := e.layout.output.vecHigh
    have := (back_low h).2
    omega
  refine ⟨(fr.mono (area_fresh J i)).trans (back.frame.mono sub),?_,?_,?_⟩
  · rw [val]
    exact CenterRAM.coord_fields.mpr fun l => (keep l).trans (out.all l)
  · intro l
    rw [val,← show (ret t).mem (J.ptr i+l.val) = J.q.reader.read J.q.M t l from out.all l]
    exact out.small l
  · have := g.start.ready.total
    have bound := (J.fresh_bound (show i ≤ J.k by omega)).2
    rw [g.pc] at time
    have before : y.time ≤ s.time + J.rate*1 := by rw [J.rate_eq]; exact g.span.time
    have after : x.state.time ≤ (ret t).time + J.rate*13 := by
      rw [J.rate_eq]; exact back.span.time
    unfold Job.roundTime
    omega

#print axioms append_fixed
#print axioms iteration
#print axioms Round.realization
#print axioms Round.result

end CVPRelease.LeafBatch
