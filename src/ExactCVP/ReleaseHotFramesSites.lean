import ExactCVP.ReleaseHotFramesCode

/-! # The exact subprograms installed before and after each LIST -/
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

open LinftySVP.Algorithm.Structured (fragment fragment_seq)

/-- The fused straight-line images contain the original instructions
of the transfers and stack operations in order. -/
theorem append_image (xs ys : Ops) : image (xs ++ ys) = image xs ++ image ys := by
  induction xs with
  | nil => rfl
  | cons op xs ih =>
    simp only [List.cons_append, image, block, LinftySVP.Algorithm.Structured.Named.Stmt.lower, fragment_seq]
    rw [fixed (xs ++ ys), fixed xs, ih, List.append_assoc]
    rfl

variable {P : Program} {pc : ℕ} {L R : Slot} {d : Frame} {slot : Slot}

theorem Frame.parts (h : Guest.Placed P pc (d.wrapper slot pc)) :
    Guest.Placed P pc (Transfers.program d.copy pc) ∧
    At P (pc+d.copy.length+1) (code (push d.regs) (pc+d.copy.length+1)) ∧
    Guest.Placed P (d.startPC pc) (slot (d.startPC pc)) ∧
    Guest.Placed P (d.stopPC slot pc) (Transfers.program cursorCopy (d.stopPC slot pc)) ∧
    At P (d.stopPC slot pc+2) (code (pop d.regs) (d.stopPC slot pc+2)) := by
  obtain ⟨pre, body, post⟩ := Frame.sites h
  rw [enter, append_image] at pre
  rw [leave, append_image] at post
  have up := Compile.placed_right pre
  have down := Compile.placed_right post
  rw [TurnStack.length, Transfers.ops, List.length_cons, List.length_map, ← Nat.add_assoc] at up
  rw [TurnStack.length] at down
  unfold Transfers.program ScheduleRAM.code TurnStack.code push pop
  rw [fixed, fixed, fixed, fixed]
  exact ⟨Compile.placed_left pre, up, body, Compile.placed_left post, down⟩

/-- All four transfers, two pushes, two LIST sites and two pops in the
same host. Absolute code lengths are evaluated at the correct slot PCs. -/
theorem placements (h : Guest.Placed P pc (program L R pc)) :
    let a := pc+61
    let b := a + (L a).length
    let c := rightPC L pc
    let d := c + (R c).length
    Guest.Placed P pc (Transfers.program left.copy pc) ∧
    At P (pc+2) (code (push left.regs) (pc+2)) ∧
    Guest.Placed P a (L a) ∧
    Guest.Placed P b (Transfers.program cursorCopy b) ∧
    At P (b+2) (code (pop left.regs) (b+2)) ∧
    Guest.Placed P (b+61) (Transfers.program right.copy (b+61)) ∧
    At P (b+64) (code (push right.regs) (b+64)) ∧
    Guest.Placed P c (R c) ∧
    Guest.Placed P d (Transfers.program cursorCopy d) ∧
    At P (d+2) (code (pop right.regs) (d+2)) := by
  obtain ⟨l,r⟩ := split h
  obtain ⟨l₁,l₂,l₃,l₄,l₅⟩ := Frame.parts l
  obtain ⟨r₁,r₂,r₃,r₄,r₅⟩ := Frame.parts r
  have pos := (pcs L R pc).2.2.1
  unfold Frame.stopPC at r₄ r₅
  rw [pos] at r₃ r₄ r₅
  exact ⟨l₁,l₂,l₃,l₄,l₅,r₁,r₂,r₃,r₄,r₅⟩

#print axioms append_image
#print axioms Frame.parts
#print axioms placements

end CVPRelease.HotFrames
