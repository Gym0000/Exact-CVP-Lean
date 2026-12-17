import ExactCVP.ReleaseRectSetup
import ExactCVP.ReleaseSpill
import ExactCVP.ReleaseFlagStage

/-!
# Fixed text around the complete rectangle search

The save area is [F,F+66). Word 126 is advanced in the machine before
the search. On return the sole source of the answer address is the
indirect read of 264. The four reported words are copied before restoring
the caller's overlapping registers.
-/
namespace CVPRelease.RectKeep

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RectSetup (Bank Raw Space Ports Payload rowWidth coeffWidth)
open RecoverRows (Answer)
open CVPRelease.Flow
open CVP.Parameters (Schedule Fits)
open CVP.Parameters renaming block → exponent

def ptr : Spill.Reg := r[126]

def slot (i : ℕ) : Spill.Reg := if hi : 134+i < 256 then ⟨134+i,hi⟩ else ptr

def regs : List Spill.Reg := (List.range 66).map slot

theorem count : regs.length = 66 := by rw [regs, List.length_map, List.length_range]

theorem index (i : ℕ) (hi : i < regs.length) : regs[i].val = 134+i := by
  have small : i < 66 := hi.trans_eq count
  simp only [regs, List.getElem_map, List.getElem_range, slot, dite_eq_left (show 134+i < 256 by omega)]

theorem valid : Spill.Valid ptr regs := by
  constructor
  · apply List.nodup_iff_injective_get.mpr
    intro i j eq
    have e : regs[i.val].val = regs[j.val].val := congrArg Fin.val eq
    rw [index, index] at e
    exact Fin.ext (Nat.add_left_cancel e)
  · intro r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    rw [index]
    simp only [ptr]
    omega

theorem mem_regs {j : ℕ} : j ∈ Spill.registers regs ↔ 134 ≤ j ∧ j < 200 := by
  rw [Spill.mem_registers]
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    rw [index]
    rw [count] at hi
    omega
  · rintro ⟨lo, hi⟩
    have lt : j-134 < regs.length := by rw [count]; omega
    exact ⟨_, List.getElem_mem lt, by rw [index]; omega⟩

def shifted (p : Bank) : Bank := { p with free := p.free+66 }

theorem shifted_space {p : Bank} {n a b c d q : ℕ} (r : Space p n a b c d q) :
    Space (shifted p) n a b c d q := by
  have grow {base len : ℕ} (h : RecoverRows.Region p.free base len) :
      RecoverRows.Region (p.free+66) base len :=
    ⟨h.high, h.bound.trans (Nat.le_add_right ..)⟩
  exact ⟨grow r.coeff, grow r.mid, grow r.diff, r.separate, grow r.other,
    grow r.shift, grow r.x, grow r.y, grow r.z⟩

def advance : Ops := [.const r[20] 66, .add r[126] r[126] r[20]]

def recover : Ops :=
  [.const r[20] 264, .load r[214] r[20], .const r[20] 66, .sub r[126] r[214] r[20]]

def report : Ops :=
  [.const r[20] 0, .add r[210] r[141] r[20], .add r[211] r[142] r[20],
   .add r[212] r[143] r[20], .add r[213] r[144] r[20]]

def enterOps : Ops := Spill.ops .save ptr 0 regs ++ advance
def leaveOps : Ops := recover ++ (report ++ Spill.ops .restore ptr 0 regs)

def enterText : Text := block enterOps
def leaveText : Text := block leaveOps

def image (os : Ops) : Program := fragment ctl (lowered (block os)) 0

def enterCode : Program := image enterOps
def leaveCode : Program := image leaveOps

/-- The host supplies only the placement and the actual solver program. -/
def program (pc : ℕ) (Z : Program) : Program :=
  enterCode ++ (RectSetup.program (pc+200) Z ++ leaveCode)

theorem enter_length : enterOps.length = 200 := by
  rw [enterOps, List.length_append, Spill.ops_length, count]
  rfl

theorem leave_length : leaveOps.length = 207 := by
  rw [leaveOps, List.length_append, List.length_append, Spill.ops_length, count]
  rfl

theorem enter_size : enterCode.length = 200 :=
  (ScheduleRAM.block_length enterOps 0).trans enter_length

theorem leave_size : leaveCode.length = 207 :=
  (ScheduleRAM.block_length leaveOps 0).trans leave_length

theorem program_length (pc : ℕ) (Z : Program) :
    (program pc Z).length = 1477 + 16 * Z.length := by
  rw [program, List.length_append, List.length_append, enter_size, leave_size,
    RectSetup.program_length]
  omega

def enterWrites (F : ℕ) := insert 126 (Spill.writes .save ptr F regs)
def leaveWrites : Finset ℕ := {20,126} ∪ rg 210 5 ∪ Spill.registers regs

theorem mem_enter {i F : ℕ} :
    i ∈ enterWrites F ↔ i = 126 ∨ i = 20 ∨ F ≤ i ∧ i < F+66 := by
  rw [enterWrites, Finset.mem_insert, Spill.mem_save, count]
  rfl

theorem mem_leave {i : ℕ} : i ∈ leaveWrites ↔
    (i = 20 ∨ i = 126) ∨ 210 ≤ i ∧ i < 215 ∨ 134 ≤ i ∧ i < 200 := by
  simp only [leaveWrites, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    mem_rg, mem_regs, or_assoc]

/-- The observed maximum is a proof parameter. The machine never computes it. -/
noncomputable def width (m : Memory) := Spill.width .save 0 regs m

theorem width_iff {m : Memory} {w : ℕ} :
    width m ≤ w ↔ ∀ j, 134 ≤ j → j < 200 → bits (m j) ≤ w := by
  rw [width, Spill.width_le_iff]
  constructor
  · intro fit j lo hi
    obtain ⟨r, hr, eq⟩ := Spill.mem_registers.mp (mem_regs.mpr ⟨lo, hi⟩)
    obtain ⟨i, lt, rfl⟩ := List.mem_iff_getElem.mp hr
    rw [← eq]
    exact fit i lt
  · intro fit i hi
    have h := mem_regs.mp (Spill.mem_registers.mpr ⟨_, List.getElem_mem hi, rfl⟩)
    exact fit _ h.1 h.2

/-- The third row index may be wider than F when both strides vanish.
The first two indices always fit below F by their two-word ID arrays. -/
def window (F c w : ℕ) : Window := ⟨258, max (F+66) c, w, by decide⟩

def unitPrice (w A : ℕ) : ℕ := 1 + 3*A + Nat.pow (w+A+3) 2

theorem unit_eq (F c w : ℕ) :
    (window F c w).unit 0 = unitPrice w (addressBits (max (F+66) c)) := by
  simp only [window, Window.unit, Window.env, Nat.max_zero]
  rfl

#print axioms regs
#print axioms advance
#print axioms recover
#print axioms report
#print axioms enterText
#print axioms leaveText
#print axioms program
#print axioms shifted_space
#print axioms width_iff
#print axioms program_length

end CVPRelease.RectKeep

