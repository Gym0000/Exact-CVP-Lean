import ExactCVP.ReleaseScheduleRAMSingle
import ExactCVP.ReleaseScheduleRAMSolver

/-! # A physical carry across the end of the inner product -/
namespace CVPRelease.ScheduleRAM.Boundary

open LinftySVP.Algorithm
open FullTile.Boundary (start)
open Split (BlockId schedule)

def carryLoc : FullTile.Locations := ⟨258,322,401,555⟩

/-- A test state just before the sixth of eighteen visits. The fixture
presents the incoming frontier directly in 220 and allows arbitrary scratch. -/
def carryWords (old : ℤ) (f j : ℕ) : ℤ :=
  if j = 100 ∨ j = 130 then 7 else if j = 101 ∨ j = 131 then 4 else
  if j = 102 ∨ j = 132 then 8 else if j = 103 ∨ j = 133 then 4 else
  if j = 104 ∨ j = 134 then 3 else if j = 108 ∨ j = 135 then 258 else
  if j = 109 ∨ j = 136 then 322 else if j = 110 ∨ j = 137 then 401 else
  if j = 111 then 555 else if j = 150 then 13 else if j = 151 then 5 else
  if j = 152 then 3 else if j = 153 then 2 else if j = 154 then 3 else
  if j = 155 then 6 else if j = 156 then 18 else if j = 220 then f else old

def carryCode : Program := headerCode ++ (epilogueCode ++ headerCode)

theorem carry_start (old : ℤ) (f pc : ℕ) :
    Cursor carryLoc 7 4 8 4 3 5 (start 555 pc (carryWords old f)).mem := by
  refine ⟨by constructor <;> rfl,by constructor <;> rfl,⟨⟨?_,rfl,rfl⟩,rfl,rfl,by decide⟩⟩
  constructor <;> rfl

/-- Both fast coordinates wrap. The second real header receives the new
frontier from the intermediate epilogue, even if it has very many bits. -/
theorem physical_carry (old : ℤ) (f : ℕ) (before after : Program) :
    let s := start 555 before.length (carryWords old f)
    let H := before ++ carryCode ++ after
    ∃ y z t, run H 8 s = PMF.pure y ∧ run H 5 y = PMF.pure z ∧ run H 8 z = PMF.pure t ∧
      run H 21 s = PMF.pure t ∧ t.pc = before.length+21 ∧
      y.mem 105 = 0 ∧ y.mem 106 = 1 ∧ y.mem 107 = 2 ∧ y.mem 111 = 555 ∧
      z.mem 150 = 12 ∧ z.mem 151 = 6 ∧ z.mem 111 = (f : ℤ) ∧
      t.mem 105 = 1 ∧ t.mem 106 = 0 ∧ t.mem 107 = 0 ∧
      t.mem 138 = 1 ∧ t.mem 139 = 0 ∧ t.mem 140 = 0 ∧
      t.mem 111 = (f : ℤ) ∧ t.mem 141 = old ∧ t.mem 145 = old ∧
      Cursor {carryLoc with pad := f} 7 4 8 4 3 6 t.mem ∧
      t.time ≤ s.time + (28+(indexWidth 7 4 8+12)^2)*8 +
        (28+(epilogueWidth 7 4 8 f+12)^2)*5 + (28+(indexWidth 7 4 8+12)^2)*8 := by
  intro s H
  have pl : Guest.Placed H s.pc carryCode := Dock.placed_between before _ after
  have h : Positive 7 4 8 3 := by constructor <;> decide
  have cur : Cursor carryLoc 7 4 8 4 3 5 s.mem := carry_start old f _
  have act := cur.cur.active_iff.mpr (by decide)
  unfold carryCode at pl
  have first := Compile.placed_left pl
  rw [← header_image s.pc] at first
  obtain ⟨y,p,out⟩ := header_placed h act rfl first
  have tail := Compile.placed_right pl
  rw [show headerCode.length = 8 from (lengths 0 0 0).2.1,← p.next] at tail
  have mid := Compile.placed_left tail
  rw [← epilogue_image y.pc] at mid
  have free : y.mem 220 = (f : ℤ) := p.frame 220 (by decide)
  obtain ⟨z,q,adv⟩ := epilogue_placed h out.active free p.live mid
  have last := Compile.placed_right tail
  rw [show epilogueCode.length = 5 from (lengths 0 0 0).2.2,← q.next,← header_image z.pc] at last
  obtain ⟨t,r,done⟩ := header_placed h (adv.more (by decide)) q.live last
  have next := (adv.cursor (cur.after_header p.frame)).after_header r.frame
  have keep (j : ℕ) (lo : 141 ≤ j) (hi : j ≤ 145) : t.mem j = s.mem j :=
    ((header_protected r.frame).incumbent j lo hi).trans
      (((epilogue_protected q.frame).incumbent j lo hi).trans
        ((header_protected p.frame).incumbent j lo hi))
  exact ⟨y,z,t,p.run_eq,q.run_eq,r.run_eq,(p.resume 13).trans ((q.resume 8).trans r.run_eq),
    by rw [r.next,q.next,p.next]; rfl,
    out.block.gx,out.block.gy,out.block.gz,p.frame 111 (by decide),
    adv.cur.left,adv.cur.next,adv.frontier,done.block.gx,done.block.gy,done.block.gz,
    done.block.liftX,done.block.liftY,done.block.liftZ,next.input.pad,
    keep 141 (by decide) (by decide),keep 145 (by decide) (by decide),next,
    r.paid.trans (Nat.add_le_add_right (q.paid.trans (Nat.add_le_add_right p.paid _)) _)⟩

#print axioms carryCode
#print axioms physical_carry
end CVPRelease.ScheduleRAM.Boundary
