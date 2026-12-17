import ExactCVP.ReleaseRiseFrameEmpty

/-! # A real coin at zero stride, with two different actual counts -/

namespace CVPRelease.RiseFrame

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured (SameOutside At fragment fragment_seq fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spill (Reg)
open Spec (Coeff)
open FlagImage (Local Stage)

namespace Boundary
open LinftySVP.Algorithm (coin run_add run_one constState step_const)
open CVPRelease.Flow (Exit)
variable {F G R k w i j : ℕ} {m u v a b : Memory} {W : Window}
  {H : Program} {s t x y z : State} {xs : List (Coeff k)}

def toss : Slot := fun _ => [.const 113 274,.const 218 274,.randBit 41]

def sample (b : Bool) : List (Coeff 0) := if b then [fun _ => 0] else []

noncomputable def done (x : State) (b : Bool) :=
  Fresh.writeState (constState (constState x 113 274) 218 274) 41 (Fresh.bitValue b) 0

theorem toss_run (live : x.halted = false) (pl : Guest.Placed H x.pc (toss x.pc)) :
    run H 3 x = coin.map (done x) := by
  let u := constState x 113 274
  let v := constState u 218 274
  have first : run H 1 x = PMF.pure u := by
    rw [run_one]
    exact step_const _ _ 113 274 live (pl 0 (by decide : 0 < 3))
  have second : run H 1 u = PMF.pure v := by
    rw [run_one]
    exact step_const _ _ 218 274 rfl (pl 1 (by decide : 1 < 3))
  rw [show 3 = 1+(1+1) by rfl,run_add,first,PMF.pure_bind,run_add,second,PMF.pure_bind]
  exact Fresh.coin_run (s := v) (d := 41) rfl (pl 2 (by decide : 2 < 3))

theorem sample_out (call : Call 265 m x.mem) (b : Bool) :
    Bounded 265 (x.pc+(toss x.pc).length) 9 x.mem (sample b) (done x b) ∧
    (done x b).time ≤ x.time+42 := by
  have same (i : ℕ) (h : i = 159 ∨ 257 ≤ i) : (done x b).mem i = x.mem i := by
    change (((x.mem.update 113 274).update 218 274).update 41 (Fresh.bitValue b)) i = _
    simp [Finsupp.update_apply,show i ≠ 113 by omega,show i ≠ 218 by omega,show i ≠ 41 by omega]
  have sel : Selected 265 274 274 (sample b) (done x b).mem := by
    refine ⟨⟨by decide,by simp,fun _ j => Fin.elim0 j⟩,le_rfl,
      fun i hi => (same i (by omega)).trans (call.clean i hi),?_,?_,?_⟩
    all_goals cases b <;> simp [done,Fresh.writeState,Fresh.bitValue,constState,
      FasterSVP.RAM.State.advance,Finsupp.update_apply,sample]
  refine ⟨⟨⟨rfl,rfl,⟨same 159 (.inl rfl),fun i lo _ => same i (.inr lo)⟩,274,274,sel⟩,?_⟩,?_⟩
  · rw [sel.width]
    cases b <;> decide
  · change x.time + 17 + 18 + 7 ≤ x.time+42
    exact le_rfl

theorem toss_worker : Worker H toss 265 9 42 s (coin.map sample) := by
  intro x _ live call pl
  have segment := (CVPRelease.Flow.exact_run (toss_run live pl) (by decide : 3 ≤ 42)).map sample
  rw [PMF.map_comp] at segment
  refine ⟨_,segment,?_,?_⟩
  · rw [PMF.map_comp]; rfl
  · intro e he
    obtain ⟨b,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp he
    exact sample_out call b

/-- Both results share the empty high interval. Their observable lengths
differ, and the PMF is the image of one actual fair RAM bit. -/
theorem randomized (h : Input 265 s.mem) (live : s.halted = false)
    (pl : Guest.Placed H s.pc (program toss s.pc)) :
    ∃ ν, Stage H s (timeBound 265 (savedWidth s.mem) 9 42) (coin.map sample)
        (Delivered H toss 265 s) ν ∧
      ν.map (fun e => readback 0 e.state.mem) = coin.map sample ∧
      ν.map (fun e => e.state.mem 168) = coin.map Fresh.bitValue ∧
      ∀ e ∈ ν.support, e.state.mem 218 = s.mem 218 ∧ e.state.pc = s.pc+65 := by
  obtain ⟨ν,all,read,_⟩ := stage h live pl toss_worker
  refine ⟨ν,all,read,?_,?_⟩
  · have label : (fun e : Exit (List (Coeff 0)) => (e.value.length : ℤ)) =
        (fun xs : List (Coeff 0) => (xs.length : ℤ)) ∘ Exit.value := rfl
    calc
      _ = ν.map (fun e => (e.value.length : ℤ)) := by
        apply CVPRelease.Repeat.map_on
        intro e he
        obtain ⟨_,_,out⟩ := (all.post e he).1.2.2.1
        exact out.count
      _ = _ := by
        rw [label,← PMF.map_comp,all.law,PMF.map_comp]
        congr 1
        funext bit
        cases bit <;> rfl
  · intro e he
    obtain ⟨_,_,out⟩ := (all.post e he).1.2.2.1
    have pc := (all.post e he).1.1
    rw [program_length] at pc
    exact ⟨out.left,pc⟩

#print axioms toss
#print axioms toss_run
#print axioms randomized
end Boundary


end CVPRelease.RiseFrame
