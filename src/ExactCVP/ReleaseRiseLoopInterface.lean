import ExactCVP.ReleaseRiseLoopPhysical

/-! # Public contracts in terms of the physical ports -/
namespace CVPRelease.RiseLoop

open LinftySVP.Algorithm (Program Memory State run)
open LinftySVP.Algorithm.Structured (At SameOutside)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open SpineLaw (Table terminal)
open FlagImage (Stage)
open CVPRelease.Flow (Exit)
open RecPlan (fair)

variable {m n j k unit : ℕ} {x : Input m n} {P body : Program}
  {entry s u z : State} {xs : Table} {μ : PMF (Exit Table)}

/-- An equivalent local implementation rule using the actual cursor
and counted child at the slot PC. No installation of a second slot is needed. -/
theorem single_iff (h : Start x entry) :
    Single x P body entry unit ↔
    ∀ j (hj : j+1 < x.frames.length) xs u,
      Request x P entry unit j hj xs u →
      At P u.pc (body.map (relocate u.pc)) →
      let a := (u.mem 217).toNat
      let f := SpineRAM.readFrame n u.mem (a-6)
      let g := SpineRAM.readFrame n u.mem a
      ∃ ν, Stage P u unit
        (SpineLaw.kernel fair x.A x.t (6 + Regime.logarithm n) f g (child u.mem))
        (Returned body entry.pc u) ν := by
  constructor
  · intro step j hj ys v r site
    dsimp only
    rw [← (r.actual h).2.2.2]
    rw [r.location] at site
    exact step j hj ys v r site
  · intro step j hj ys v r site
    rw [(r.actual h).2.2.2]
    exact step j hj ys v r (by rw [r.location]; exact site)

theorem Booted.library (b : Booted x P entry s) :
    Runs (ScheduleRAM.window x.firstFree.size) boot entry.mem 4 bootWrites (fun v => v = s.mem) ∧
    PrefixIn boot entry.mem 4 bootWrites ∧ SameOutside bootWrites entry.mem s.mem ∧
    run P 4 entry = PMF.pure s ∧ s.pc = header entry.pc ∧ s.halted = false ∧
    s.time = entry.time + Clear.blockCharge bootOps entry.mem :=
  ⟨b.path.library,b.path.written,b.path.frame,b.path.run_eq,b.path.next,b.path.live,b.path.clock⟩

theorem Trail.boot {hj : j < x.frames.length}
    (tr : Trail x P body entry unit j hj xs z k) :
    ∃ s r, Booted x P entry s ∧ k = 4+r ∧ z ∈ (run P r s).support := by
  induction tr with
  | first _ boot => exact ⟨_,0,boot,rfl,(PMF.mem_support_pure_iff ..).mpr rfl⟩
  | @step i _ _ _ _ _ e _ _ turn ih =>
    obtain ⟨s,r,b,eq,rest⟩ := ih
    refine ⟨s,r+(scanTicks x (i+1)+(e.ticks+1)),b,by rw [eq,Nat.add_assoc],?_⟩
    rw [LinftySVP.Algorithm.run_add,PMF.mem_support_bind_iff]
    exact ⟨_,rest,turn.physical⟩

theorem Finish.library (a : Finish x P body entry unit s z) :
    Runs (SpineRise.window x.d n x.fieldBits) SpineRise.text s.mem 31 SpineRise.writes
      (fun v => v = z.mem) ∧
    PrefixIn SpineRise.text s.mem 31 SpineRise.writes ∧
    SameOutside SpineRise.writes s.mem z.mem ∧
    LinftySVP.Algorithm.run P 33 s = PMF.pure z ∧ z.pc = donePC body entry.pc ∧
    z.mem 164 = s.mem 164 ∧ z.mem 167 = s.mem 167 ∧ z.mem 168 = s.mem 168 := by
  obtain ⟨u,scan,jump⟩ := a.path
  obtain ⟨t,v,b⟩ := scan.path
  have raw := v.placed.exec
  have frame := scan.frame
  rw [← jump.same] at frame
  have path := raw.path
  have pre := raw.pre
  rw [SpineRise.ticks_zero] at path pre
  refine ⟨⟨t.mem,31,path,le_rfl,?_,raw.frame,pre⟩,pre,frame,a.run.1,a.location,
    SpineRise.preserved frame _ (by decide),SpineRise.preserved frame _ (by decide),
    SpineRise.preserved frame _ (by decide)⟩
  rw [jump.same,b.same]

/-- Every supported exit contains the bootstrap, each auxiliary invocation
with both neighboring physical states, and a final reader return. -/
theorem Complete.visits (c : Complete x P body entry unit μ)
    (e : Exit Table) (he : e ∈ μ.support) :
    (∃ s r, Booted x P entry s ∧ e.ticks = 4+r ∧ e.state ∈ (run P r s).support) ∧
    (∀ i, i+1 < (entry.mem 218).toNat →
      ∃ h : i+1 < x.frames.length, Occurs x P body entry unit i h e.state e.ticks) ∧
    (∃ s k, e.ticks = k+33 ∧ s ∈ (run P k entry).support ∧
      Head x entry unit 0 x.length.1 e.value s ∧ Finish x P body entry unit s e.state) := by
  have tr := (c.path.post e he).1
  obtain ⟨s,k,prev,last,eq⟩ := tr
  obtain ⟨t,r,b,fuel,tail⟩ := prev.boot
  refine ⟨⟨t,r+33,b,by omega,?_⟩,?_,⟨s,k,eq,prev.physical,prev.head c.start,last⟩⟩
  · rw [LinftySVP.Algorithm.run_add,PMF.mem_support_bind_iff]
    exact ⟨s,tail,by rw [last.run.1,PMF.mem_support_pure_iff]⟩
  · intro i hi
    rw [c.start.output.count,Int.toNat_natCast] at hi
    exact ⟨hi,((c.path.post e he).1).visit hi⟩

/-- Each externally supplied hypothesis beyond the data and code placement
is a single auxiliary emission from the live slot PC. -/
theorem from_output (hn : 0 < n) (high : 257 ≤ x.d) (pos : 0 < x.variance)
    (value : (x.seed.num : ℚ) / x.seed.den = x.variance)
    (out : SpineRAM.Output x.a x.d (CVPBase.gsLengthSq x.A) x.variance
      x.cache x.seed entry.mem)
    (metadata : Metadata x entry.mem) (clean : Guest.Clean (entry.mem 217).toNat entry.mem)
    (live : entry.halted = false) (site : At P entry.pc (program body entry.pc))
    (single : Single x P body entry unit) :
    ∃ μ, Complete x P body entry unit μ ∧
      μ.map (fun e => child e.state.mem) =
        (RecPlan.build fair n (6 + Regime.logarithm n) x.A x.t x.variance).map SpineLaw.erase := by
  rw [out.cursor,Int.toNat_natCast] at clean
  obtain ⟨ν,c⟩ := complete ⟨hn,high,pos,value,out,metadata,clean,live⟩ site single
  exact ⟨ν,c,c.physical_law⟩

#print axioms single_iff
#print axioms Booted.library
#print axioms Finish.library
#print axioms Complete.visits
#print axioms from_output
end CVPRelease.RiseLoop
