import ExactCVP.ReleaseTurnStack
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseHotSetup
import ExactCVP.ReleaseFlagStage

/-! # The two LIST call sites and their fixed register banks -/
namespace CVPRelease.HotFrames

open LinftySVP.Algorithm (Program State Memory run bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open TurnStack
open Spill (Reg Checked)
open Spec (Coeff)
open FlagImage (Stage)
open CVPRelease.Flow (Exit)
open scoped RSA.Machine.Primitives

/-- The slot receives its actual absolute start PC. -/
abbrev Slot := ℕ → Program

structure Frame where
  copy : List Transfers.Link
  regs : List Reg

def left : Frame :=
  ⟨[(r[158], r[218])],
    [r[158], r[232], r[234], r[239], r[240], r[241], r[221], r[222], r[224],
     r[105], r[120], r[123], r[126], r[152], r[153], r[154], r[155]]⟩

def right : Frame :=
  ⟨[(r[159], r[218]), (r[157], r[41])],
    [r[157], r[158], r[159], r[221], r[222], r[240], r[241]]⟩

def cursorCopy : List Transfers.Link := [(r[225], r[248])]

namespace Frame

def bank (d : Frame) := d.regs.map Fin.val
def enter (d : Frame) := Transfers.ops d.copy ++ pushOps d.regs
def leave (d : Frame) := Transfers.ops cursorCopy ++ popOps d.regs
def put (d : Frame) : Text := block d.enter
def take (d : Frame) : Text := block d.leave
def putWrites (d : Frame) (F : ℕ) := Transfers.touched d.copy ∪ pushWrites F d.regs
def takeWrites (d : Frame) := Transfers.touched cursorCopy ∪ popWrites d.regs
def limit (d : Frame) (F : ℕ) := top F d.regs
def startPC (d : Frame) (pc : ℕ) := pc + d.enter.length
def stopPC (d : Frame) (slot : Slot) (pc : ℕ) :=
  d.startPC pc + (slot (d.startPC pc)).length
def nextPC (d : Frame) (slot : Slot) (pc : ℕ) := d.stopPC slot pc + d.leave.length

def wrapper (d : Frame) (slot : Slot) (pc : ℕ) : Program :=
  image d.enter ++ (slot (d.startPC pc) ++ image d.leave)

structure Legal (d : Frame) : Prop where
  valid : Valid d.regs
  moves : Transfers.valid d.copy
  away : 212 ∉ Transfers.touched d.copy
  ports : ∀ r ∈ d.regs, r.val ≠ 41 ∧ r.val ≠ 218 ∧ r.val ≠ 248

theorem enter_length (d : Frame) : d.enter.length = d.copy.length + 1 + ticks d.regs := by
  simp only [enter, List.length_append, Transfers.ops, List.length_cons, List.length_map,
    push_length]

theorem leave_length (d : Frame) : d.leave.length = 2 + ticks d.regs := by
  rw [leave, List.length_append, pop_length]
  rfl

theorem advance (d : Frame) (slot : Slot) (pc : ℕ) :
    pc + (d.wrapper slot pc).length = d.nextPC slot pc := by
  simp only [wrapper, List.length_append, TurnStack.length, nextPC, stopPC, startPC, Nat.add_assoc]

variable {d : Frame} {slot : Slot} {P : Program} {pc : ℕ}

theorem sites (h : Guest.Placed P pc (d.wrapper slot pc)) :
    Guest.Placed P pc (image d.enter) ∧
    Guest.Placed P (d.startPC pc) (slot (d.startPC pc)) ∧
    Guest.Placed P (d.stopPC slot pc) (image d.leave) := by
  unfold wrapper at h
  have rest := Compile.placed_right h
  rw [TurnStack.length] at rest
  exact ⟨Compile.placed_left h, Compile.placed_left rest, Compile.placed_right rest⟩

end Frame

theorem left_legal : left.Legal :=
  ⟨legal_valid (by decide), by simp [left, Transfers.valid, Transfers.src, Transfers.dest],
    by decide, by simp [left]⟩

theorem right_legal : right.Legal :=
  ⟨legal_valid (by decide), by simp [right, Transfers.valid, Transfers.src, Transfers.dest],
    by decide, by simp [right]⟩

theorem cursor_valid : Transfers.valid cursorCopy := by
  simp [cursorCopy, Transfers.valid, Transfers.src, Transfers.dest]

theorem limits (F : ℕ) : left.limit F = F + 18 ∧ right.limit F = F + 8 :=
  ⟨rfl, rfl⟩

theorem lengths : left.enter.length = 61 ∧ left.leave.length = 61 ∧
    right.enter.length = 32 ∧ right.leave.length = 31 := by
  simp only [Frame.enter_length, Frame.leave_length]
  decide

def program (L R : Slot) (pc : ℕ) : Program :=
  left.wrapper L pc ++ right.wrapper R (left.nextPC L pc)

def rightPC (L : Slot) (pc : ℕ) := pc + 154 + (L (pc+61)).length
def exitPC (L R : Slot) (pc : ℕ) :=
  pc + 185 + (L (pc+61)).length + (R (rightPC L pc)).length

theorem pcs (L R : Slot) (pc : ℕ) :
    left.startPC pc = pc + 61 ∧
    left.nextPC L pc = pc + 122 + (L (pc + 61)).length ∧
    right.startPC (left.nextPC L pc) = rightPC L pc ∧
    right.nextPC R (left.nextPC L pc) = exitPC L R pc := by
  obtain ⟨a,b,c,d⟩ := lengths
  simp only [Frame.nextPC, Frame.startPC, Frame.stopPC, a, b, c, d, rightPC, exitPC]
  have h : pc+61+(L (pc+61)).length+61+32 = pc+154+(L (pc+61)).length := by omega
  rw [h]
  exact ⟨trivial, by omega, rfl, by omega⟩

theorem program_length (L R : Slot) (pc : ℕ) :
    (program L R pc).length = 185 + (L (pc+61)).length + (R (rightPC L pc)).length := by
  have h : pc + (program L R pc).length = exitPC L R pc := by
    rw [program, List.length_append, ← Nat.add_assoc, Frame.advance, Frame.advance,
      (pcs L R pc).2.2.2]
  unfold exitPC at h
  omega

theorem split {P : Program} {L R : Slot} {pc : ℕ}
    (h : Guest.Placed P pc (program L R pc)) :
    Guest.Placed P pc (left.wrapper L pc) ∧
    Guest.Placed P (left.nextPC L pc) (right.wrapper R (left.nextPC L pc)) := by
  unfold program at h
  have endSite := Compile.placed_right h
  rw [Frame.advance] at endSite
  exact ⟨Compile.placed_left h, endSite⟩

theorem installed_program (L R : Slot) (before after : Program) :
    Guest.Placed (before ++ program L R before.length ++ after) before.length
      (program L R before.length) := by
  intro i hi
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

#print axioms left
#print axioms right
#print axioms cursorCopy
#print axioms Frame.put
#print axioms Frame.take
#print axioms Frame.wrapper
#print axioms program
#print axioms split
#print axioms pcs
#print axioms program_length

end CVPRelease.HotFrames
