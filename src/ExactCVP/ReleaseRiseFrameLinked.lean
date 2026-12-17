import ExactCVP.ReleaseRiseFrameTransient

/-! # Boundary execution with arbitrary caller and dirty low memory -/

namespace CVPRelease.RiseFrame

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured (SameOutside At fragment fragment_seq fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spill (Reg)
open Spec (Coeff)
open FlagImage (Local Stage)

namespace Boundary
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Algorithm (run_add)
open FullTile.Boundary (start clean)
variable {F G R k w i j : ℕ} {m u v a b : Memory} {W : Window}
  {H : Program} {s t x y z : State} {xs : List (Coeff k)}

theorem slot_length (pc : ℕ) : (slot pc).length = 16 := by
  rw [slot,ScheduleRAM.code_length]
  rfl

theorem clobber (h : Input 265 s.mem) (live : s.halted = false)
    (height : s.mem 160 = 7) (site : Guest.Placed H s.pc (program slot s.pc)) :
    ∃ x t y z, Branch H slot 265 16 s x y z signed ∧
      run H 38 s = PMF.pure t ∧ t.mem 159 = -8 ∧ t.mem 265 = -8 ∧
      run H 78 s = PMF.pure z ∧ z.pc = s.pc+78 ∧ z.halted = false ∧
      Output 265 275 274 s.mem signed z.mem ∧ z.mem 274 = -13 ∧ z.mem 168 = 1 := by
  obtain ⟨left,worker,_⟩ := sites site
  obtain ⟨x,p⟩ := enter_placed h live left
  rw [← p.pc] at worker
  obtain ⟨b,path,kept,sel⟩ := example_path p.call height
  obtain ⟨y,mem,pc,running,spans⟩ := path.steps x rfl
  have law := (spans H p.live worker _ le_rfl).run
  have seen : y ∈ (run H 16 x).support := by rw [law,PMF.mem_support_pure_iff]
  rw [← mem] at kept sel
  have ret : y.pc = resumePC slot s.pc := by
    rw [pc,p.pc,resumePC,slot_length]
    rfl
  have out : Inner 265 (resumePC slot s.pc) x.mem signed y := ⟨ret,running p.live,kept,275,274,sel⟩
  obtain ⟨z,q⟩ := finish site p seen out
  have result := q.post.result.output sel
  have hit : At H x.pc (fragment ctl (lowered (block damage)) x.pc) := by
    change At H x.pc (fragment ctl (.seq (lowered (block damage))
      (.seq (lowered (block repair)) (lowered (block row)))) x.pc) at worker
    rw [fragment_seq] at worker
    exact Compile.placed_left worker
  obtain ⟨bad,anchor,cell⟩ := broken x.mem
  obtain ⟨t,mem',_,_,spans'⟩ := bad.exactRun.steps x rfl
  have early : run H 7 x = PMF.pure t := (spans' H p.live hit _ le_rfl).run
  have endAt := q.pc
  rw [program_length,slot_length] at endAt
  have digit : z.mem 274 = -13 := result.cells ⟨0,by decide⟩ ⟨0,by decide⟩
  exact ⟨x,t,y,z,q,by rw [show 38 = 31+7 by rfl,run_add,p.run_eq,PMF.pure_bind,early],
    by rw [mem',anchor],by rw [mem',cell],q.pure law,endAt,q.post.live,result,digit,result.count⟩

def initial (junk : ℤ) (i : ℕ) : ℤ :=
  if i = 160 then 7 else if i = 164 then 265 else if i = 218 then 2 else junk

/-- At minimum frontier, a different new count and the signed word
both survive, while 218 returns to two. No suffix instruction executes. -/
theorem linked (before after : Program) (junk : ℤ) :
    let s := start 265 before.length (initial junk)
    let H := before ++ program slot before.length ++ after
    s.mem 20 = junk ∧ s.mem 159 = junk ∧
    ∃ t z, run H 38 s = PMF.pure t ∧ t.mem 159 = -8 ∧ t.mem 265 = -8 ∧
      run H 78 s = PMF.pure z ∧ z.halted = false ∧ H[z.pc]? = after[0]? ∧
      z.mem 160 = 7 ∧ z.mem 163 = junk ∧ z.mem 164 = 275 ∧
      z.mem 167 = 274 ∧ z.mem 168 = 1 ∧ z.mem 205 = junk ∧ z.mem 217 = junk ∧
      z.mem 218 = 2 ∧ z.mem 257 = junk ∧ z.mem 264 = junk ∧ z.mem 274 = -13 ∧
      readback 1 z.mem = signed ∧ Guest.Clean 275 z.mem := by
  intro s H
  have input : Input 265 s.mem := ⟨le_rfl,rfl,clean 265 before.length (initial junk)⟩
  have site : Guest.Placed H s.pc (program slot s.pc) := Dock.placed_between before _ after
  obtain ⟨_,t,_,z,_,early,broken,cell,path,pc,live,out,digit,count⟩ := clobber input rfl rfl site
  have eq : z.pc = (before ++ program slot before.length).length := by
    rw [pc,List.length_append,program_length,slot_length]
    rfl
  have suffix : H[z.pc]? = after[0]? := by
    rw [eq]
    unfold H
    rw [List.getElem?_append_right le_rfl,Nat.sub_self]
  exact ⟨rfl,rfl,t,z,early,broken,cell,path,live,suffix,out.height,out.denom,out.next.free,
    out.base,count,out.original,out.cursor,out.left,out.saved.prior _ (by decide) (by decide),
    out.saved.prior _ (by decide) (by decide),digit,out.toChild.read,out.next.clean⟩

#print axioms clobber
#print axioms linked

end Boundary


end CVPRelease.RiseFrame
