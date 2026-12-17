import ExactCVP.ReleaseScheduleRAMBoundary

/-! # A one-visit control fixture at an arbitrary embedding -/
namespace CVPRelease.ScheduleRAM.Boundary

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open FullTile.Boundary (start)
open Split (BlockId schedule)

/-- The first tile is already the last. The input to the frontier copy is
300, while the old region 258–299 contains an unrestricted word. -/
def singleWords (old : ℤ) (k : ℕ) : ℤ :=
  if k = 100 then 1 else if k = 101 then 2 else if k = 102 then 3 else
  if k = 103 then 0 else if k = 104 then side else
  if 108 ≤ k ∧ k ≤ 111 then 258 else if k = 220 then 300 else old

def singleLoc : FullTile.Locations := ⟨258,258,258,258⟩

/-- Juxtapose the three control texts for a test, with the return register
already populated. Both external gaps have zero duration in this fixture. -/
def singleCode (p : ℕ) : Program :=
  (code prologue p ++ code header (p+24)) ++ code epilogue (p+32)

theorem single_length (p : ℕ) : (singleCode p).length = 37 := by
  simp only [singleCode,List.length_append,code_length,prologue_size,header_size,epilogue_size]

theorem single (old : ℤ) (before after : Program) :
    let s := start 300 before.length (singleWords old)
    let H := before ++ singleCode before.length ++ after
    s.mem 20 = old ∧ s.mem 150 = old ∧ s.mem 141 = old ∧ s.mem 111 = 258 ∧
    ∃ v y t, ∃ g : BlockId 1 2 3 side,
      run H 37 s = PMF.pure t ∧ t.pc = before.length + 37 ∧ H[t.pc]? = after[0]? ∧
      Return H prologueOps (prologueWidth singleLoc 1 2 3 0 side) 24 prologueWrites s v ∧
      Chain H v [Round.mk v y y t g 300] t ∧ schedule 1 2 3 side = [g] ∧
      FullTile.Descriptors singleLoc 0 g y.mem ∧
      y.mem 150 = 1 ∧ y.mem 151 = 0 ∧ t.mem 150 = 0 ∧ t.mem 151 = 1 ∧
      t.mem 111 = 300 ∧ t.mem 220 = 300 ∧ Guest.Clean 300 t.mem ∧
      t.mem 258 = old ∧ t.mem 299 = old ∧ t.mem 141 = 0 ∧ t.mem 142 = old ∧
      t.mem 145 = old ∧ t.mem 159 = old ∧ t.mem 256 = old ∧
      t.time ≤ s.time + (28 + (prologueWidth singleLoc 1 2 3 0 side+12)^2)*24 +
        (28+(indexWidth 1 2 3+12)^2)*8 + (28+(epilogueWidth 1 2 3 300+12)^2)*5 := by
  intro s H
  have h : Positive 1 2 3 side := by constructor <;> decide
  have x : Inputs singleLoc 1 2 3 0 side s.mem := by constructor <;> rfl
  have here : Guest.Placed H s.pc (singleCode s.pc) := Dock.placed_between before _ after
  unfold singleCode at here
  obtain ⟨v,y,g,p,q,first,pc,live,_,visit,desc,flag,kept,_⟩ :=
    first_visit h x rfl (Compile.placed_left here)
  have place := Compile.placed_right here
  rw [List.length_append,code_length,code_length,prologue_size,header_size,
    show 24+8 = 32 by rfl,← pc] at place
  have free : y.mem 220 = (↑(300 : ℕ) : ℤ) :=
    (q.frame 220 (by decide)).trans (p.frame 220 (by decide))
  obtain ⟨t,e,out⟩ := epilogue_placed h visit.active free live place
  have last := out.last (by decide)
  have valid : Round.Valid H (Round.mk v y y t g 300) :=
    ⟨(p.started h x).active.pos,q,visit.block,fun _ _ => rfl,free,e⟩
  have tr : Chain H v [Round.mk v y y t g 300] t :=
    .step valid (next := t) (fun _ _ => rfl) (.done last.1)
  have order : schedule 1 2 3 side = [g] := (traversal h x p tr).1.symm
  have pos : t.pc = before.length+37 := by rw [e.next,pc,Nat.add_assoc]; rfl
  have resume : H[t.pc]? = after[0]? := by
    have endPC : t.pc = (before ++ singleCode before.length).length := by
      rw [List.length_append,single_length,pos]
    rw [endPC,List.getElem?_append_right le_rfl,Nat.sub_self]
  have hi (k : ℕ) (hk : 157 ≤ k) : t.mem k = s.mem k :=
    (e.frame k (by rw [mem_epilogueWrites]; omega)).trans
      ((q.frame k (by rw [mem_headerWrites]; omega)).trans
       (p.frame k (by rw [mem_prologueWrites]; omega)))
  have clean : Guest.Clean 300 t.mem := fun k hk =>
    (hi k (by omega)).trans (FullTile.Boundary.clean 300 before.length (singleWords old) k hk)
  have one : y.mem 150 = 1 := by rw [visit.active.cur.left]; rfl
  have zero : y.mem 151 = 0 := by rw [visit.active.cur.next]; rfl
  refine ⟨rfl,rfl,rfl,rfl,v,y,t,g,?_,pos,resume,p,tr,order,desc,one,zero,last.1,last.2.1,
    out.frontier,(e.frame 220 (by decide)).trans free,clean,hi 258 (by decide),hi 299 (by decide),
    (e.frame 141 (by decide)).trans flag,(e.frame 142 (by decide)).trans (kept _ (by decide) (by decide)),
    (e.frame 145 (by decide)).trans (kept _ (by decide) (by decide)),hi 159 (by decide),
    hi 256 (by decide),?_⟩
  · rw [show 37 = 32+5 by rfl,run_add,first,PMF.pure_bind,e.run_eq]
  · exact e.paid.trans (Nat.add_le_add_right
      (q.paid.trans (Nat.add_le_add_right p.paid _)) _)

#print axioms singleCode
#print axioms single

end CVPRelease.ScheduleRAM.Boundary
