import ExactCVP.ReleasePeelRAMWindow

/-! # One physical pass around the back edge -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.PeelRAM
open LayerInit (Source Valid nextSource)

open Edge (ExactRun)
open LayerInit (ticks middleBudget middleWrites)

noncomputable def bodyWrites (a : Source) := middleWrites a ∪ advanceRegs

def cycleTicks (a : Source) (t : ℕ) := 1 + (ticks a.u + t + 7) + 2

/-- Each invocation uses the same branch target. The five observations are
the entry of the middle call, the end of setup, the end of emission,
the end of the adapter, and the next guard. -/
structure Round (W : Window) (P : Image) (a : Source) (B : ℕ)
    (s x w z y back : CPU) (t : ℕ) : Prop where
  start : Entry a B s.mem
  valid : Valid a
  high : 257 < a.p
  enough : Enough W a B
  on : 0 < s.mem 102
  test : execute P 1 s = PMF.pure x
  site : x.pc = s.pc+3
  same : x.mem = s.mem
  linked : LayerInit.MiddleLinked P x a w z t
  moves : Groups.Returned W (z.pc+7) P z (block advanceOps) 7 advanceRegs
    (Entry (nextSource a) B) y 7
  path : ExactRun W body s.mem y.mem (ticks a.u+t+7) (bodyWrites a)
  jump : execute P 2 y = PMF.pure back
  run : execute P (cycleTicks a t) s = PMF.pure back
  pc : back.pc = s.pc
  live : back.halted = false
  mem : back.mem = y.mem.update ctl 1
  next : Entry (nextSource a) B back.mem
  nextValid : Valid (nextSource a)
  nextHigh : 257 < (nextSource a).p
  nextEnough : Enough W (nextSource a) B
  shrink : 2*(nextSource a).u ≤ a.u ∧ (nextSource a).table.coeffBits ≤ a.table.coeffBits ∧
    (nextSource a).table.pathBits ≤ a.table.pathBits
  placed : At P back.pc (LayerInit.code loop back.pc)

variable {W : Window} {P : Image} {a : Source} {B k t : ℕ} {s x w z y back : CPU}

theorem round (h : Valid a) (high : 257 < a.p) (e : Entry a B s.mem)
    (level : a.j = k+1) (ok : Enough W a B) (live : s.halted = false)
    (placed : At P s.pc (LayerInit.code loop s.pc)) :
    ∃ x w z y back t, Round W P a B s x w z y back t := by
  have parts : At P s.pc (fragment ctl (.whilePos 102 (lowered body)) s.pc) := placed
  obtain ⟨test,_,branch,edge⟩ := parts.whileParts
  have on : 0 < s.mem 102 := by rw [e.input.level,level]; omega
  let x := testState 102 (s.pc+3) s
  have pc : x.pc = s.pc+3 := by simp [x,LinftySVP.Algorithm.Structured.testState_pc,on]
  have atBody : At P x.pc (LayerInit.code body x.pc) := pc.symm ▸ branch
  obtain ⟨w,z,t,linked,call⟩ := middle_call (s := x) h high e rfl atBody.first
  have limit := (middle_end level B).trans ok.last
  obtain ⟨v,moves,ready,hb,hp,hu,hx,hr⟩ := reuse (s := x) h high e level linked limit ok.level
  have atMoves : At P z.pc (LayerInit.code (block advanceOps) z.pc) :=
    linked.returned.pc.symm ▸ atBody.second
  obtain ⟨y,mem,ypc,alive,all⟩ := moves.steps z rfl
  subst v
  have adapter := (all P linked.returned.live atMoves _ le_rfl).run
  have returned := certify (Q := Entry (nextSource a) B) moves adapter linked.returned.live
    atMoves le_rfl le_rfl ready
  have atBack : At P y.pc [.const ctl 1,.jmpPos ctl s.pc] := by
    rw [ypc,linked.returned.pc,pc,Nat.add_assoc]
    exact edge
  let back := transfer ctl s.pc y
  have backPc : back.pc = s.pc := transfer_pc ..
  have jump : execute P 2 y = PMF.pure back := run_transfer _ _ _ _ (alive linked.returned.live) atBack
  have beginRun : execute P 1 s = PMF.pure x := test_run live test
  have full := LayerJoin.follow (LayerJoin.follow beginRun
    (LayerJoin.follow linked.returned.span.run adapter)) jump
  exact ⟨x,w,z,y,back,t,e,h,high,ok,on,beginRun,pc,rfl,linked,returned,
    LayerJoin.append (widen call limit ok.layer) moves,jump,full,backPc,rfl,rfl,
    ready.ctrl hb,hb,hp,ok.next level hx hr,⟨hu,hx,hr⟩,backPc.symm ▸ placed⟩

theorem Round.bound (r : Round W P a B s x w z y back t) :
    cycleTicks a t ≤ middleBudget a + 10 := by
  have cost : ticks a.u + t ≤ middleBudget a := r.linked.returned.bound
  unfold cycleTicks
  omega

theorem Round.charged (r : Round W P a B s x w z y back t) :
    RouteKeysRAM.Paid P s back (cycleTicks a t) ∧ RouteKeysRAM.Paid P z y 7 ∧
    RouteKeysRAM.Paid P y back 2 :=
  ⟨RouteKeysRAM.paid_of_run r.run r.live,RouteKeysRAM.paid_of_run r.moves.span.run r.moves.live,
    RouteKeysRAM.paid_of_run r.jump r.live⟩

theorem Round.registers (r : Round W P a B s x w z y back t) :
    back.mem 102 = s.mem 102 - 1 ∧ back.mem 103 = z.mem 212 ∧
    back.mem 104 = z.mem 110 ∧ back.mem 106 = z.mem 111 ∧ back.mem 113 = z.mem 115 ∧
    back.mem 105 = s.mem 105 ∧ back.mem 114 = s.mem 114 ∧ back.mem 116 = s.mem 116 := by
  have out := r.linked.returned.value
  have head := r.linked.initial.returned.value
  have m := r.next.input
  have i := r.start.input
  have stop : z.mem 115 = ((nextSource a).p : ℤ) := (out.kept 115 (.inl (by decide))).trans head.endPtr
  refine ⟨?_,m.rows.trans out.emitted.input.args.count.symm,m.src.trans out.args.outX.symm,
    m.paths.trans out.args.outR.symm,m.free.trans stop.symm,m.mat.trans i.mat.symm,
    m.groups.trans i.groups.symm,r.next.total.trans r.start.total.symm⟩
  have pos := r.on
  rw [m.level,i.level,next_level]
  rw [i.level] at pos
  omega

#print axioms round
#print axioms Round.registers
#print axioms Round.charged

end CVPRelease.PeelRAM
