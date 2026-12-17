import ExactCVP.ReleaseEmptyTreeAppend

/-! # Re-entry with the returned heap frontier -/

namespace CVPRelease.EmptyTree
open LinftySVP.Algorithm (Memory Program State run run_add bits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP CVP.BinaryFiber CVP.IntegerAveraging
open FlagImage (Stage Local)
open CVPRelease.Flow (Exit Segment)
open Guest (Clean)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

namespace Args
variable (a : Args)

noncomputable def advance (x : a.Label) : Args :=
  { a with p := a.next x, old := a.old + (a.roots x).length, left := a.left-1 }

def restartWidth := a.width+a.peelAddress 0
def restartTime := Transfers.price restart a.restartWidth

theorem next_bits (x : a.Label) : (a.next x).size ≤ a.peelAddress 0 := by
  have b : (a.next x).size ≤ a.n.size+a.j.size+a.u.size+a.B.size+a.peelBase.size+10 :=
    PeelRAM.free_size (a.source x) a.B
  simp only [peelAddress,PeelRAM.addressRate,RouteKeysRAM.Table.bitCount_eq]
  omega

noncomputable def writes (x : a.Label) :=
  treeWrites a x ∪ a.copyWrites x ∪ Transfers.touched restart

end Args

variable {a : Args} {x : a.Label} {xs : List (Vec a.n)} {m : Memory}
  {P : Program} {s z y : State} {v : a.Matrix → State}
  {out final copied ret : a.Label → State} {delay : a.Label → ℕ} {q : ℕ}

theorem Data.restart_bound (h : Data a x m) :
    Transfers.bounded restart a.restartWidth m := by
  have b := a.next_bits x
  simp [Transfers.bounded,restart,Transfers.read,Transfers.src]
  simp only [h.j,h.u,h.free,Setup.bits_nat,Args.restartWidth,Args.width,
    RouteKeysRAM.Table.bitCount_eq]
  omega

theorem writes_bank (hi : 265 ≤ a.p) (base : 256 < a.base)
    (h : Bank q) : q ∉ a.writes x := by
  have low : 256 < a.dst := base.trans_le (Nat.le_add_right ..)
  rw [Args.writes,Finset.mem_union,Finset.mem_union,not_or,not_or,Args.copyWrites,
    AppendRoots.mem_writes,mem_restart]
  refine ⟨⟨tree_bank hi h,?_⟩,?_⟩ <;> unfold Bank Quiet at h <;> omega

theorem writes_high (hi : 256 < q) (early : q < a.p ∨ a.next x ≤ q)
    (apart : q < a.dst ∨ a.dst+a.words x ≤ q) : q ∉ a.writes x := by
  rw [Args.writes,Finset.mem_union,Finset.mem_union,not_or,not_or,Args.copyWrites,
    AppendRoots.mem_writes,mem_restart]
  exact ⟨⟨tree_high hi early,by omega⟩,by omega⟩

/-- After restart, 102, 103 and 113 belong to the next tree. The append
breakpoint retains the complete old peel header. -/
structure Returned (a : Args) (xs : List (Vec a.n)) (s : State) (x : a.Label) (z : State) :
    Prop where
  pc : z.pc = s.pc+1191
  live : z.halted = false
  input : Input (a.advance x) z.mem
  data : Data a x z.mem
  controller : AppendRoots.Controller a.base (a.left-1) (xs++a.roots x) z.mem
  frame : SameOutside (a.writes x) s.mem z.mem

abbrev Reset (P : Program) (a : Args) (y z : State) :=
  ScheduleRAM.Return P (Transfers.ops restart) a.restartWidth 4 (Transfers.touched restart) y z

theorem reset (h : Input a s.mem) (room : Room a xs s.mem)
    (r : Collected a xs s x y) (site : At P y.pc (Transfers.program restart y.pc)) :
    ∃ z, Reset P a y z ∧ Returned a xs s x z := by
  obtain ⟨z,run,_,read⟩ := Transfers.execute restart_valid r.data.restart_bound r.live site
  have data := r.data.keep (w := z.mem)
    (fun q _ _ l k p _ _ => run.frame q (by rw [mem_restart]; omega))
    (fun q ge => run.frame q (by have := h.high; rw [mem_restart]; omega))
  have ctrl := r.controller.keep (v := z.mem)
    (fun q l u => run.frame q (by rw [mem_restart]; omega))
    (fun q b _ => run.frame q (by have := room.high; rw [mem_restart]; omega))
  have fr : SameOutside (a.writes x) s.mem z.mem := r.frame.union_trans run.frame
  simp [Transfers.loaded,restart,Transfers.dest,Transfers.src,Transfers.read,
    r.data.j,r.data.u,r.data.free] at read
  have len := ctrl.stored
  rw [List.length_append,room.length] at len
  exact ⟨z,run,⟨by rw [run.next,r.pc]; rfl,run.live,
    ⟨data.dim,data.cols,read.1,read.2.1,read.2.2,data.total,len,ctrl.ptr,ctrl.remaining,
      (fr 150 (writes_bank h.high room.high (caller (by decide) (by decide)))).trans h.empty,
      h.high.trans (a.next_ge x),data.clean⟩,data,ctrl,fr⟩⟩

/-- All four families refer to actual states in a single placement. -/
structure Physical (P : Program) (s : State) (a : Args) (xs : List (Vec a.n))
    (v : a.Matrix → State) (out final copied ret : a.Label → State) (delay : a.Label → ℕ) :
    Prop extends Appended P s a xs v out final copied delay where
  reset : ∀ x, Reset P a (copied x) (ret x)
  returned : ∀ x, Returned a xs s x (ret x)

theorem placed (h : Input a s.mem) (room : Room a xs s.mem) (live : s.halted = false)
    (site : At P s.pc (code s.pc)) :
    ∃ v out final copied ret delay, Physical P s a xs v out final copied ret delay := by
  obtain ⟨v,out,final,copied,delay,r⟩ := append h room live site.first
  have tail (x : a.Label) : At P (copied x).pc (Transfers.program restart (copied x).pc) := by
    rw [(r.result x).pc]
    exact site.second
  choose ret calls done using fun x => reset h room (r.result x) (tail x)
  exact ⟨v,out,final,copied,ret,delay,r,calls,done⟩

namespace Returned
variable (r : Returned a xs s x z)
include r

theorem bank (old : 265 ≤ a.p) (h : 140 ≤ q) (u : q ≤ 159) : z.mem q = s.mem q :=
  r.frame q (writes_bank old r.controller.high (caller h u))

theorem high (hi : 256 < q) (early : q < a.p ∨ a.next x ≤ q)
    (apart : q < a.dst ∨ a.dst+a.words x ≤ q) : z.mem q = s.mem q :=
  r.frame q (writes_high hi early apart)

theorem more (pos : 1 < a.left) (all : a.base+(a.old+a.left*a.B)*a.n ≤ a.p) :
    Room (a.advance x) (xs++a.roots x) z.mem := by
  have len : (xs++a.roots x).length = (a.advance x).old := by
    exact Nat.cast_injective (R := ℤ) (r.controller.stored.symm.trans r.input.stored)
  apply Room.of_quota (a := a.advance x) (by change 0 < a.left-1; omega) r.controller.high len r.controller.words
  change a.base+(a.old+(a.roots x).length+a.B)*a.n ≤ a.next x
  have lim : 2*a.B ≤ a.left*a.B := Nat.mul_le_mul_right _ pos
  have := a.cap x
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega :
    a.old+(a.roots x).length+a.B ≤ a.old+a.left*a.B)) _).trans (all.trans (a.next_ge x))

end Returned

#print axioms Args.restartTime
#print axioms reset
#print axioms placed
#print axioms Returned.more
end CVPRelease.EmptyTree
