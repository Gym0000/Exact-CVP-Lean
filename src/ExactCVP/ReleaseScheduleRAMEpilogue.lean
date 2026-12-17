import ExactCVP.ReleaseScheduleRAMHeader

/-! # Consume exactly one visit and forward the returned frontier -/
namespace CVPRelease.ScheduleRAM

open CVP.BlockSearch
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FullTile (Locations)
open Split (BlockId schedule)

variable {a b c d T i f B : ℕ} {m u : Memory} {l : Locations}
  {H : Program} {s : State} {g : BlockId a b c T} {xs : List (BlockId a b c T)}

/-- The input to this fragment is the intervening body's return memory.
Nothing requires its incumbent, scratch or old padding to equal earlier values. -/
structure Advanced (a b c T i f : ℕ) (m u : Memory) : Prop where
  cur : Current a b c T (i+1) u
  inc : u 151 = m 151 + 1
  dec : u 150 = m 150 - 1
  copied : u 111 = m 220
  frontier : u 111 = (f : ℤ)
  frame : SameOutside epilogueWrites m u

theorem epilogue_checked (h : Positive a b c T) (r : Active a b c T i m)
    (free : m 220 = (f : ℤ)) (bound : epilogueWidth a b c f ≤ B) :
    ∃ u, Checked B epilogueOps m u epilogueWrites ∧ Advanced a b c T i f m u := by
  have ix : indexWidth a b c ≤ B := by unfold epilogueWidth at bound; omega
  have wf : addressBits f ≤ ((window B).env 0).width := by
    rw [epilogueWidth_eq] at bound
    exact wide (by omega)
  obtain ⟨wi,wl⟩ := counter_width h r.cur.le ix
  have safe : safeBlock (window B) epilogueOps m := by
    simp [epilogueOps,safeBlock,safeOp,Named.Op.lower,Op.instruction,Op.eval,operands,
      memoryAddresses,Finsupp.update_apply,r.cur.next,r.cur.left,free,
      wi,wl,wf,zero_width,one_width]
    simp [window]
  have writes : writesIn epilogueWrites epilogueOps m := by
    simp [epilogueOps,writesIn,Named.Op.lower,Op.writeAddress,mem_epilogueWrites]
  let u := evalBlock epilogueOps m
  have path : Checked B epilogueOps m u epilogueWrites := ⟨safe,writes,rfl⟩
  have regs : u 151 = m 151 + 1 ∧ u 150 = m 150 - 1 ∧ u 111 = m 220 := by
    simp [u,epilogueOps,evalBlock,Named.Op.lower,Op.eval,Finsupp.update_apply]
  have kept := r.cur.constants.keep (u := u)
    (fun j lo hi => path.frame j (by rw [mem_epilogueWrites]; omega))
  refine ⟨u,path,⟨kept,?_,?_,r.lt⟩,regs.1,regs.2.1,regs.2.2,regs.2.2.trans free,path.frame⟩
  · rw [regs.1,r.cur.next,Int.natCast_succ]
  · have lt := r.lt
    rw [regs.2.1,r.cur.left]
    omega

theorem epilogue_runs (h : Positive a b c T) (r : Active a b c T i m)
    (free : m 220 = (f : ℤ)) :
    Runs (window (epilogueWidth a b c f)) epilogue m 5 epilogueWrites
      (Advanced a b c T i f m) := by
  obtain ⟨_,path,out⟩ := epilogue_checked h r free le_rfl
  exact path.runs rfl out

theorem epilogue_placed (h : Positive a b c T) (r : Active a b c T i s.mem)
    (free : s.mem 220 = (f : ℤ)) (live : s.halted = false)
    (here : Guest.Placed H s.pc (code epilogue s.pc)) :
    ∃ t, Return H epilogueOps (epilogueWidth a b c f) 5 epilogueWrites s t ∧
      Advanced a b c T i f s.mem t.mem := by
  obtain ⟨_,path,out⟩ := epilogue_checked h r free le_rfl
  obtain ⟨t,mv,mem⟩ := path.placed rfl epilogue_size (by decide) rfl live here
  exact ⟨t,mv,mem.symm ▸ out⟩

namespace Advanced

variable (e : Advanced a b c T i f m u)
include e

theorem balance : u 150 + u 151 = (count a b c T : ℤ) := e.cur.balance

theorem tail (r : Remaining m (g :: xs)) : Remaining u xs := by
  have hi : m 151 = (i : ℤ) := by
    have := e.inc
    have := e.cur.next
    omega
  have last := r.tail
  rw [hi,Int.toNat_natCast] at last
  rw [← last]
  exact e.cur.remaining

theorem done_iff : u 150 = 0 ↔ i+1 = count a b c T := e.cur.done_iff

theorem more (hi : i+1 < count a b c T) : Active a b c T (i+1) u :=
  e.cur.active_iff.mpr hi

theorem last (hi : i+1 = count a b c T) :
    u 150 = 0 ∧ u 151 = (count a b c T : ℤ) ∧
      Remaining (a := a) (b := b) (c := c) (T := T) u [] :=
  ⟨e.done_iff.mpr hi,e.cur.finish (e.done_iff.mpr hi)⟩

theorem inputs (r : Inputs l a b c d T m) : Inputs {l with pad := f} a b c d T u := by
  cases r
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,e.frontier⟩ <;>
    rw [e.frame _ (by decide)] <;> assumption

theorem saved (r : Saved l a b c d T m) : Saved {l with pad := f} a b c d T u := by
  have same := r.keep (u := u) (fun j lo hi => e.frame j (by rw [mem_epilogueWrites]; omega))
  cases same
  constructor <;> assumption

theorem block (r : BlockAt g m) : BlockAt g u :=
  r.keep (fun j hj => e.frame j (by rw [mem_epilogueWrites]; omega))

/-- Transport the actual returned clean tail. There is no clearing of
used workspace and no assertion that the old frontier is clean. -/
theorem clean (high : 151 < f) (tailClean : Guest.Clean f m) : Guest.Clean f u := by
  intro j hj
  exact (e.frame j (by rw [mem_epilogueWrites]; omega)).trans (tailClean j hj)

end Advanced

#print axioms epilogue_checked
#print axioms epilogue_runs
#print axioms epilogue_placed
#print axioms Advanced.tail
#print axioms Advanced.last
#print axioms Advanced.clean

end CVPRelease.ScheduleRAM
