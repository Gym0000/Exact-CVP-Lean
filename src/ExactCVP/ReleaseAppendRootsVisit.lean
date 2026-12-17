import ExactCVP.ReleaseAppendRootsBudget

/-! # One real iteration, from test through return to the same PC -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.AppendRoots
open CVP.IntegerAveraging
open LayerInit (Source Valid)
open EmitPairs (Trace forward)
open Edge (Log ExactRun loopLog)
open Chunks (Access blockLog indirect)

namespace Forest

open PeelRAM (answer firstFree)

variable {n base floor k j : ℕ} {s x y w z back : CPU} {P : Image}
  {a : Source} {B : ℕ} {xs : List (Vec a.n)} {ts : List (Tree a.n)}

/-- The intermediate CPUs witness a single placed execution. The body
clock includes preparation, the actual peel clock and the exact copy clock. -/
inductive Visit (P : Image) (base : ℕ) : {n : ℕ} → Tree n → List (Vec n) → ℕ →
    CPU → CPU → ℕ → Prop where
  | mk {a : Source} {B left k : ℕ} {xs : List (Vec a.n)} {s x y w z back : CPU}
      (test : execute P 1 s = PMF.pure x)
      (prep : execute P 24 x = PMF.pure y)
      (site : y.pc = s.pc+27)
      (entry : PeelRAM.Entry a B y.mem)
      (before : Controller base (left+1) xs y.mem)
      (linked : Linked P a B base left xs y w z k)
      (jump : execute P 2 z = PMF.pure back)
      (mem : back.mem = z.mem.update ctl 1) :
      Visit P base (.mk a B) xs left s back (24+(k+ticks (words a B)))

structure Round (P : Image) (base : ℕ) {n : ℕ} (t : Tree n) (xs : List (Vec n))
    (ts : List (Tree n)) (s z back : CPU) (j : ℕ) : Prop where
  visit : Visit P base t xs ts.length s back j
  path : ExactRun (t.window xs.length ts.length) body s.mem z.mem j (t.changes base xs.length)
  bound : j ≤ 24+t.bound
  test : s.mem 119 = ((ts.length+1 : ℕ) : ℤ)
  width : mag (s.mem 119) ≤ ((t.window xs.length ts.length).env 0).width
  room : 256 < (t.window xs.length ts.length).hi
  run : execute P (1+j+2) s = PMF.pure back
  live : back.halted = false
  pc : back.pc = s.pc
  mem : back.mem = z.mem.update ctl 1
  next : Ready base (xs++t.roots) ts back.mem

theorem round (h : Layout floor base xs (.mk a B::ts)) (ready : Ready base xs (.mk a B::ts) s.mem)
    (live : s.halted = false) (placed : At P s.pc (image s.pc)) :
    ∃ z back j, Round P base (.mk a B) xs ts s z back j := by
  let t := Tree.mk a B
  let W := combinedWindow a B xs.length ts.length
  have ok : PeelRAM.Enough W a B := ⟨le_rfl,Nat.le_add_right ..⟩
  have ⟨r,hroom⟩ := h.head
  obtain ⟨head,setup,atCall,edge⟩ := site placed
  have test : s.mem 119 = ((ts.length+1 : ℕ) : ℤ) := ready.controller.remaining
  have on : 0 < s.mem 119 := by rw [test]; omega
  let x := testState 119 (s.pc+3) s
  have atX : x.pc = s.pc+3 := by simp [x,LinftySVP.Algorithm.Structured.testState_pc,on]
  have atSetup : At P x.pc (LayerInit.code prepare x.pc) := atX.symm ▸ setup
  have start : execute P 1 s = PMF.pure x := test_run live head
  obtain ⟨p,lo,pos,all⟩ := ready.descriptors
  rw [List.flatMap_cons] at all
  have desc : WordsAt s.mem p (description a B) := (split_words all).1
  have hi : base ≤ a.p := (Nat.le_add_right ..).trans hroom.prior
  obtain ⟨u,path,entry,ctrls⟩ := prepare_exact r.valid ok (left := ts.length) ready.controller hi
    lo pos desc (ready.data _ List.mem_cons_self)
  obtain ⟨y,mem,pc,alive,spans⟩ := path.steps x rfl
  subst u
  have prep := (spans P rfl atSetup _ le_rfl).run
  have siteY : y.pc = s.pc+27 := by rw [pc,atX,Nat.add_assoc]; rfl
  have call : At P y.pc (combinedCode y.pc) := siteY.symm ▸ atCall
  obtain ⟨w,z,k,linked⟩ := link r.valid r.high entry.input entry.total ctrls hroom (alive rfl) call
  have atBack : At P z.pc [.const ctl 1,.jmpPos ctl s.pc] := by
    rw [show z.pc = y.pc+964 from linked.returned.pc,siteY,Nat.add_assoc]
    exact edge
  let back := transfer ctl s.pc z
  have jump : execute P 2 z = PMF.pure back := run_transfer _ _ _ _ linked.returned.live atBack
  have bodyRun := LayerJoin.follow prep linked.returned.span.run
  have full := LayerJoin.follow (LayerJoin.follow start bodyRun) jump
  have exactBody := LayerJoin.append path linked.path
  have width : mag (s.mem 119) ≤ (W.env 0).width := by
    rw [test]
    apply data_word
    change (ts.length+1).size ≤ W.width
    simp only [W,combinedWindow,window]
    omega
  have keep (q : ℕ) (high : 256 < q)
      (sep : q < base ∨ finish base xs (t::ts) ≤ q ∧ q < floor) : z.mem q = s.mem q := by
    apply exactBody.frame
    intro hit
    have ge := r.starts
    have bound : cursor base xs + (answer a B).length*a.n ≤ finish base xs (t::ts) := by
      rw [finish_cons,show t.roots = answer a B from rfl]
      simpa only [cursor_append] using cursor_le base (xs++answer a B) ts
    have first : base ≤ cursor base xs := Nat.le_add_right ..
    rcases Tree.high (t := t) (base := base) (old := xs.length) high hit with work | copy
    · have small : a.p ≤ q := work.1
      omega
    · change cursor base xs ≤ q ∧ q < cursor base xs + (answer a B).length*a.n at copy
      omega
  have next := Ready.advance h ready linked.returned.value.controller keep
  exact ⟨z,back,_,.mk start prep siteY entry ctrls linked jump rfl,exactBody,
    Nat.add_le_add_left linked.returned.bound 24,test,width,ok.room r.valid,full,rfl,
    transfer_pc ..,rfl,next⟩

#print axioms round

end Forest
end CVPRelease.AppendRoots
