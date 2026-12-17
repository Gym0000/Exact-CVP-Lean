import ExactCVP.ReleaseRiseLoopPhysical
import ExactCVP.ReleaseRiseLoopTests

/-! # Two calls to one installed slot, with signed raw data -/
namespace CVPRelease.RiseLoop

open LinftySVP.Algorithm (Memory State Program run)
open LinftySVP.Algorithm.Structured (At)
open RSA.RAM.Lib
open SpineRAM (front pivot bottom small seed)
open SpineLaw (Table terminal)
open CVPRelease.Flow (Exit)
open WindowStep (testA test_lengths)

abbrev three := fixtureInput small seed

theorem cut_zero : (Projector.step testA small 2).cut.val = 0 := by
  rw [← SpineLaw.initial_step,test_lengths]
  decide

theorem cost_three : overhead three 2 = 716 := by
  rw [overhead,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero]
  unfold scanTicks three
  rw [three_frames,SpineRise.three_counts.1,SpineRise.three_counts.2.1]

theorem top_words {z : State} {body : Program} {entry : State} {unit : ℕ} {xs : Table}
    (o : Output three body entry unit xs z) :
    WordsAt z.mem 170 [0,-3,-55340232221128654848,1,0,0,2,0,0,0] := by
  have row : WordsAt z.mem 170 (SpineRAM.record
    (Spine.call (CVPBase.gsLengthSq testA) 0 small 2) seed ++ [2,0,0,0]) := o.ports.2.2.2.1
  rw [test_lengths] at row
  convert row using 1
  decide

theorem next_words {u : State} {P : Program} {entry : State} {unit : ℕ} {xs : Table}
    {hi : 1 < three.frames.length} (a : Request three P entry unit 0 hi xs u) :
    WordsAt u.mem 170 [0,1,64,1,1,0,2,9*2^112,9*2^128,1] := by
  have q := a.current
  have words := q.words
  obtain ⟨num,den,mode⟩ := q.choice.emit 0 rfl (Nat.lt_of_succ_lt hi)
  rw [num,den,mode] at words
  have idx : (three.frames[0]'three.length.1).result.index = 1 := by
    rw [three.first]
    change (Spine.call (CVPBase.gsLengthSq testA) 0 small 2).result.index = 1
    rw [test_lengths]; decide
  rw [idx] at words
  simp only [three,three_frames,List.getElem_cons_succ,List.getElem_cons_zero] at words
  convert words using 1
  decide

/-- For the signed seed, count three forces two emissions at the same PC.
Both one-frame exit lengths are part of the stated total. The second
call consumes the actual table produced by the first. -/
theorem both_calls {P body : Program} {entry z : State} {unit k : ℕ} {xs : Table}
    (h : Start three entry) (pc : entry.pc = 237)
    (tr : Traversal three P body entry unit xs z k) :
    ∃ u v : State, ∃ a b : Exit Table,
      Request three P entry unit 1 three_bound terminal u ∧
      Request three P entry unit 0 (Nat.lt_of_succ_lt three_bound) a.value v ∧
      u.pc = 313 ∧ v.pc = 313 ∧
      u.mem 218 = 2 ∧ v.mem 218 = 1 ∧ z.mem 218 = 0 ∧
      child v.mem = a.value ∧ b.value = xs ∧ k = 753 + a.ticks + b.ticks ∧
      WordsAt v.mem 170 [0,1,64,1,1,0,2,9*2^112,9*2^128,1] ∧
      WordsAt z.mem 170 [0,-3,-55340232221128654848,1,0,0,2,0,0,0] := by
  obtain ⟨t,ys,s,v,b,w,prev,turn,last,value,total⟩ :=
    tr.last_turn (Nat.lt_of_succ_lt three_bound)
  have len : three.frames.length = 3 := by rw [three,three_frames]; rfl
  have out := tr.output h
  cases prev with
  | first eq _ => omega
  | @step _ _ child t₀ u _ a _ before first =>
    cases before with
    | step _ _ => omega
    | first _ boot =>
      have r := first.request
      have q := turn.request
      refine ⟨u,v,a,b,r,q,by rw [r.location,pc]; rfl,by rw [q.location,pc]; rfl,
        r.current.loaded.count,q.current.loaded.count,out.current.loaded.count,
        q.child_eq,value,?_,next_words q,top_words out⟩
      have ticks : scanTicks three 1 = 357 ∧ scanTicks three 2 = 357 := by
        unfold scanTicks three
        rw [three_frames,SpineRise.three_counts.2.1,SpineRise.three_counts.1]
        exact ⟨rfl,rfl⟩
      rw [total,ticks.1,ticks.2]
      omega

/-- A full conditional test from the real producer, with an arbitrary host
continuation and arbitrary contents of the disposable registers. -/
theorem zero_cut (dirty : Memory) (body after : Program) :
    let P := host body after
    ∃ s entry : State, s.pc = 7 ∧ entry.pc = 237 ∧
      run P 2717 s = PMF.pure entry ∧ Start three entry ∧
      ∀ unit, Single three P body entry unit →
        ∃ μ, Complete three P body entry unit μ ∧
          μ.map (fun e => child e.state.mem) =
            (RecPlan.build RecPlan.fair 2 8 three.A three.t three.variance).map SpineLaw.erase ∧
          ∀ e ∈ μ.support, ∃ a b : ℕ, a ≤ unit ∧ b ≤ unit ∧
            e.ticks = 753+a+b ∧ e.state.pc = 314+body.length ∧
            WordsAt e.state.mem 170 [0,-3,-55340232221128654848,1,0,0,2,0,0,0] := by
  intro P
  obtain ⟨s,entry,_,pc,loc,go,h,site,_,cnt,_⟩ := first_call dirty body after 0
  refine ⟨s,entry,pc,loc,go,h,?_⟩
  intro unit single
  obtain ⟨μ,c⟩ := complete (x:=three) h site single
  refine ⟨μ,c,?_,?_⟩
  · have law := c.physical_law
    rw [show 6 + Regime.logarithm 2 = 8 by decide] at law
    exact law
  · intro e he
    have tr := (c.path.post e he).1
    obtain ⟨calls,len,cap,time⟩ := tr.fuel h
    rw [cnt] at len
    have two : calls.length = 2 := by omega
    obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp two
    have out := c.output e he
    refine ⟨a,b,cap a (by simp),cap b (by simp),?_,?_,top_words out⟩
    · change e.ticks = 37 + overhead three 2 + [a,b].sum at time
      rw [cost_three,List.sum_cons,List.sum_singleton] at time
      omega
    · rw [out.location,loc,program_length]; omega

#print axioms both_calls
#print axioms zero_cut
end CVPRelease.RiseLoop
