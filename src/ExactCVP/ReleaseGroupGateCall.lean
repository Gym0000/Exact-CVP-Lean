import ExactCVP.ReleaseGroupGatePlaced

/-! # Physical instruction cut points, including the jump over the builder -/

namespace CVPRelease.GroupGate

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Coeff)
open Edge (TableAt RowAt ExactRun)
open GroupBuild (Below)
open TileRows (hashPairs chosen)
open FlexBucket (emitted pairedIDs)

open LinftySVP.Algorithm (run_one step_const constState)

variable {m n : ℕ} {D : Data m n} {a : D.Draw} {P : Program} {s y z : State} {i k w : ℕ}

namespace Execution

variable (x : Execution D a w P y z k)
include x

theorem at_guard {g : Memory} (path : ExactRun (D.window a w) guardText y.mem g i guardRegs) :
    ∃ t, run P i y = PMF.pure t ∧ t.mem = g ∧ t.pc = y.pc+13 ∧ t.halted = false ∧
      At P t.pc (fragment ctl (lowered branch) t.pc) := by
  have h : At P y.pc (fragment ctl (.seq (lowered guardText) (lowered branch)) y.pc) :=
    x.placed
  obtain ⟨t,mem,pc,live,span⟩ := path.steps y rfl
  exact ⟨t,(span P x.start h.first _ le_rfl).run,mem,pc,live x.start,pc ▸ h.second⟩

/-- The rejected path arrives at the transfer with the flag already set.
The final two steps really execute the placed control store and jump. -/
theorem jump (bad : z.mem 255 = 1) :
    ∃ i t, k = i+2 ∧ run P i y = PMF.pure t ∧ t.pc = y.pc+15 ∧ t.halted = false ∧
      t.mem 255 = 1 ∧ At P t.pc [.const 256 1,.jmpPos 256 (y.pc+447)] ∧
      run P 2 t = PMF.pure z ∧ z = transfer 256 (y.pc+447) t := by
  obtain ⟨g,i,_,guardPath,d,skip,_⟩ := x.path.via
  have fail : ¬D.Pass a := not_le.mpr (x.output.decision.2.1.mp bad)
  have off := d.bit.trans (ite_eq_right fail)
  obtain ⟨t,runG,mem,pc,live,place⟩ := x.at_guard guardPath
  obtain ⟨head,flag,_,_,_⟩ := branch_parts place
  let u := testState 250 (t.pc+4) t
  have npc : u.pc = t.pc+1 := by
    simp [u,LinftySVP.Algorithm.Structured.testState_pc,mem,off]
  let v := constState u 255 1
  have toV : run P (i+2) y = PMF.pure v := by
    have flagAt : P[u.pc]? = some (.const 255 1) := by rw [npc]; exact flag
    rw [LinftySVP.Algorithm.run_add,runG,PMF.pure_bind]
    change run P (1+1) t = _
    rw [LinftySVP.Algorithm.run_add,test_run live head,PMF.pure_bind]
    exact (run_one P u).trans (step_const P u 255 1 rfl flagAt)
  have vpc : v.pc = y.pc+15 := by change u.pc+1 = _; rw [npc,pc]
  have back : At P v.pc [.const 256 1,.jmpPos 256 (y.pc+447)] := by
    rw [vpc]
    have c := (placement x.placed).1
    change At P _ ([.jmpPos 250 (y.pc+17),.const 255 1] ++
      [.const 256 1,.jmpPos 256 (y.pc+447)]) at c
    exact c.right
  have exit := x.result
  rw [(skip fail).1,show i+4 = i+2+2 from rfl,LinftySVP.Algorithm.run_add,toV,PMF.pure_bind] at exit
  refine ⟨i+2,v,(skip fail).1,toV,vpc,rfl,?_,back,exit,?_⟩
  · change (u.mem.update 255 1) 255 = _
    simp
  · have eq := (PMF.mem_support_pure_iff z z).mpr rfl
    rw [← exit,LinftySVP.Algorithm.Structured.run_transfer P 256 _ v rfl back] at eq
    exact (PMF.mem_support_pure_iff ..).mp eq

/-- No value-only substitution at the call site. The state that executes
the builder is reached by the same program on the same clock, and the
call returns in precisely the remaining number of steps. -/
theorem call (e : Entry D a y.mem) (ok : D.Pass a) :
    ∃ i t j, i ≤ 28 ∧ k = i+j ∧ run P i y = PMF.pure t ∧ t.pc = y.pc+32 ∧
      t.halted = false ∧ At P t.pc (GroupBuild.program t.pc) ∧
      D.BuildEntry a t.mem ∧ t.mem 224 = y.mem 213 ∧ t.mem 221 = y.mem 214 ∧
      t.mem 248 = y.mem 213 + 2*y.mem 214 ∧
      j ≤ GroupBuild.ticks (D.e a) D.v m n ∧ run P j t = PMF.pure z ∧
      ExactRun (D.window a w) GroupBuild.buildText t.mem z.mem j (buildWrites D a) ∧
      D.BuildResult a t.mem z.mem := by
  obtain ⟨g,i,bound,guardPath,d,_,go⟩ := x.path.via
  obtain ⟨v,j,len,setup,args,le,build,res⟩ := go ok
  obtain ⟨t,runG,mem,pc,live,place⟩ := x.at_guard guardPath
  obtain ⟨head,_,_,_,body⟩ := branch_parts place
  let u := testState 250 (t.pc+4) t
  have npc : u.pc = t.pc+4 := by
    simp [u,LinftySVP.Algorithm.Structured.testState_pc,mem,d.bit,ok]
  have atSetup : At P u.pc (fragment ctl (.seq (lowered (block setupOps))
      (lowered GroupBuild.buildText)) u.pc) := npc ▸ body
  obtain ⟨r,rm,rpc,rl,span⟩ := setup.steps u mem
  subst v
  have toR : run P (i+(1+15)) y = PMF.pure r := by
    rw [LinftySVP.Algorithm.run_add,runG,PMF.pure_bind,LinftySVP.Algorithm.run_add,
      test_run live head,PMF.pure_bind]
    exact (span P rfl atSetup.first _ le_rfl).run
  have atR : r.pc = y.pc+32 := by rw [rpc,npc,pc,setup_size]
  have stop : k = i+(1+15)+j := by omega
  have exit := x.result
  rw [stop,LinftySVP.Algorithm.run_add,toR,PMF.pure_bind] at exit
  have base := e.base
  have cnt : y.mem 214 = (D.e a : ℤ) := by rw [D.size a ok,e.count]
  refine ⟨i+(1+15),r,j,by omega,stop,toR,atR,rl rfl,?_,args,
    args.ports.ids.trans base.symm,args.ports.count.trans cnt.symm,?_,le,exit,build,res⟩
  · rw [atR]
    exact (placement x.placed).2
  · rw [args.ports.free,base,cnt]
    change ((D.base + 2*D.e a : ℕ) : ℤ) = _
    simp

end Execution

#print axioms Execution.at_guard
#print axioms Execution.jump
#print axioms Execution.call

end CVPRelease.GroupGate
