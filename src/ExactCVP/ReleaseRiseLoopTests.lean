import ExactCVP.ReleaseRiseLoopFixture

/-! # Boundary executions starting with the actual descent -/
namespace CVPRelease.RiseLoop

open LinftySVP.Algorithm (Program Memory State run)
open LinftySVP.Algorithm.Structured (At)
open RSA.RAM.Lib
open SpineRAM (front pivot bottom large small seed)
open SpineLaw (terminal)
open WindowStep (testA testC testData test_lengths)
open CVPBase (gsLengthSq)

def stopSeed : PickScan.Fraction := ⟨36893488147419103232,2⟩

theorem stop_plan :
    Spine.plan testData large 2 = [Spine.call testData 0 large 2] :=
  SpineRAM.singleton_plan (by decide)

theorem stop_fuel : SpineRAM.fuel testData large testC stopSeed = 985 := by
  let f := Spine.call testData 0 large 2
  have stop : f.result.variance = none := by unfold f; decide
  have price : SpineRAM.selectFuel testData testC f stopSeed = 956 := by unfold f; decide
  rw [SpineRAM.fuel,stop_plan,SpineRAM.loopFuel_single,SpineRAM.roundFuel,SpineRAM.bodyFuel,
    SpineRAM.armFuel,stop,price]
  rfl

/-- A halt physically installed at the slot cannot be reached. The same
machine reaches the caller alive with the old raw seed, and no row words. -/
theorem skip_halt (dirty : Memory) (after : Program) :
    let x := fixtureInput large stopSeed
    let P := host [.halt] after
    ∃ s entry z : State, s.pc = 7 ∧ entry.pc = 237 ∧
      run P 985 s = PMF.pure entry ∧ entry.mem 217 = 280 ∧ entry.mem 218 = 1 ∧
      P[313]? = some .halt ∧ run P 37 entry = PMF.pure z ∧
      run P 1022 s = PMF.pure z ∧ z.pc = 315 ∧ z.halted = false ∧
      WordsAt z.mem 170 [0,36893488147419103232,2,1,2,1,2,0,0,0] ∧
      z.mem 164 = 280 ∧ z.mem 167 = 280 ∧ z.mem 168 = 1 ∧
      Guest.Clean 280 z.mem ∧ Complete x P [.halt] entry 0 (PMF.pure ⟨terminal,z,37⟩) := by
  intro x P
  obtain ⟨s,entry,pc,loc,d,h,site,_⟩ := fixture [.halt] after dirty (p:=stopSeed)
    (by decide : 0 < large) (by norm_num [stopSeed,large])
  have down : run P (SpineRAM.fuel (gsLengthSq testA) large testC stopSeed) s =
      PMF.pure entry := d.span.run
  have len : x.frames.length = 1 := by
    change (Spine.plan (gsLengthSq testA) large 2).length = 1
    rw [test_lengths,stop_plan]; rfl
  have cnt : entry.mem 218 = 1 := (show entry.mem 218 = (x.frames.length : ℤ) from
    h.output.count).trans (by rw [len]; rfl)
  have ptr : entry.mem 217 = 280 := (show entry.mem 217 = (SpineRAM.top 274 x.frames.length : ℤ)
    from h.output.cursor).trans (by rw [len]; rfl)
  obtain ⟨z,runZ,ok,o,freeZ,baseZ,countZ,_⟩ := no_aux h site cnt
  have get := (sites site).fetch 0 (by decide)
  rw [loc] at get
  rw [test_lengths,stop_fuel] at down
  have endAt := o.location
  rw [loc,program_length] at endAt
  have clean := o.bank.clean
  rw [free,freeZ,ptr] at clean
  refine ⟨s,entry,z,pc,loc,down,ptr,cnt,get,runZ,SpineRAM.join_run down runZ,endAt,o.live,
    ?_,freeZ.trans ptr,baseZ.trans ptr,countZ,clean,ok⟩
  have words : WordsAt z.mem 170 (SpineRAM.record (Spine.call (gsLengthSq testA) 0 large 2)
      stopSeed ++ [2,0,0,0]) := o.ports.2.2.2.1
  rw [test_lengths] at words
  convert words using 1
  decide

theorem three_frames : (fixtureInput small seed).frames = [front,pivot,bottom] := by
  change Spine.plan (gsLengthSq testA) small 2 = _
  rw [test_lengths,SpineRAM.three_plan]

theorem three_bound : 1+1 < (fixtureInput small seed).frames.length := by
  rw [three_frames]; decide

theorem pivot_index {fs : List (Spine.Frame 2)} (eq : fs = [front,pivot,bottom])
    (h : 1 < fs.length) : fs[1].result.index = 1 := by
  subst fs; exact (by decide : pivot.result.index = 1)

/-- The signed first cut is zero. Before requiring any code at the emission
site, execute the whole descent, boot and terminal read through the count test. -/
theorem first_call (dirty : Memory) (body after : Program) (unit : ℕ) :
    let x := fixtureInput small seed
    let P := host body after
    ∃ s entry u : State, s.pc = 7 ∧ entry.pc = 237 ∧ run P 2717 s = PMF.pure entry ∧
      Start x entry ∧ At P entry.pc (program body entry.pc) ∧
      entry.mem 217 = 292 ∧ entry.mem 218 = 3 ∧
      run P 361 entry = PMF.pure u ∧ run P 3078 s = PMF.pure u ∧
      u.pc = 313 ∧ u.mem 217 = 286 ∧ u.mem 218 = 2 ∧
      u.mem 164 = 292 ∧ u.mem 167 = 292 ∧ u.mem 168 = 1 ∧
      WordsAt u.mem 170 [1,18446744073709551616,1,1,1,1,1,18014398509481984,4096,1] ∧
      Request x P entry unit 1 three_bound terminal u := by
  intro x P
  obtain ⟨s,entry,pc,loc,d,h,site,_⟩ := fixture body after dirty (by decide : 0 < small)
    SpineRAM.seed_value
  have down : run P (SpineRAM.fuel (gsLengthSq testA) small testC seed) s =
      PMF.pure entry := d.span.run
  rw [test_lengths,SpineRAM.three_time] at down
  have len : x.frames.length = 3 := by rw [show x.frames = _ from three_frames]; rfl
  have addr : x.firstFree = 292 := by rw [Input.firstFree,len]; rfl
  have ptr : entry.mem 217 = (x.firstFree : ℤ) := h.output.cursor
  have cnt : entry.mem 218 = (x.frames.length : ℤ) := h.output.count
  obtain ⟨t,b⟩ := booted h (sites site)
  have ready := b.head h unit three_bound len.symm
  obtain ⟨u,a⟩ := scan h (sites site) ready
  have req := request h ready (k:=4) (by rw [b.path.run_eq,PMF.mem_support_pure_iff]) a
  have go := SpineRAM.join_run b.path.run_eq a.go
  rw [scanTicks,three_frames,SpineRise.three_counts.1] at go
  have eq (i : ℕ) (li : 140 ≤ i) (ui : i ≤ 169) :=
    SpineRise.preserved a.frame i (.inr (.inl ⟨li,ui⟩))
  have q := req.current
  refine ⟨s,entry,u,pc,loc,down,h,site,by rw [ptr,addr]; rfl,by rw [cnt,len]; rfl,
    go,SpineRAM.join_run down go,by rw [req.location,loc]; rfl,q.loaded.ptr,q.loaded.count,
    by rw [eq 164 (by decide) (by decide),b.cursor,show (fixtureInput small seed).firstFree = _ from addr]; rfl,
    by rw [eq 167 (by decide) (by decide),b.addr,show (fixtureInput small seed).firstFree = _ from addr]; rfl,
    (eq 168 (by decide) (by decide)).trans b.count,?_,req⟩
  have words := q.words
  obtain ⟨num,den,mode⟩ := q.choice.emit 1 rfl (Nat.lt_of_succ_lt three_bound)
  rw [num,den,mode] at words
  simp only [three_frames, List.getElem_cons_succ,List.getElem_cons_zero] at words
  convert words using 1
  rw [pivot_index three_frames (Nat.lt_of_succ_lt three_bound)]
  decide

#print axioms skip_halt
#print axioms first_call
end CVPRelease.RiseLoop
