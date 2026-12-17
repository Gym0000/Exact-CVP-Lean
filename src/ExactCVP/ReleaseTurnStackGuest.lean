import ExactCVP.ReleaseTurnStackDepth

/-! # A destructive guest for testing the 42-word caller at F = 265 -/

namespace CVPRelease.TurnStack

open LinftySVP.Algorithm (Program State Memory run run_add bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spill (Reg Checked)

open CVPRelease.Flow (Exit Segment)
open FlagImage (Stage)
open Spec (Coeff)
open OrientFork (Resident)

open LinftySVP.Algorithm.Structured.Named.Op (lower)
open scoped RSA.Machine.Primitives

namespace Boundary

/-- Overwrite the backup and 129 temporarily, and destroy 257, 212, 105 and 245.
The backup is read first to permit the guest to restore the promised endpoint. -/
def disturb : Ops :=
  [.const r[20] 308, .load r[22] r[20], .const r[21] (-91), .store r[20] r[21],
   .const r[129] (-3), .const r[20] 257, .store r[20] r[21],
   .const r[212] (-7), .const r[105] 0, .const r[245] 0]

def deliver : Ops :=
  [.const r[20] 308, .store r[20] r[22], .const r[129] 309,
   .const r[217] 309, .const r[21] (-41), .store r[217] r[21], .const r[225] 310]

def guest := disturb ++ deliver
def touched : Finset ℕ := {20, 21, 22, 105, 129, 212, 217, 225, 245, 257, 308, 309}

def answer : Coeff 1 := fun _ => -41

variable {m u : Memory} {s z : State} {P : Program}

theorem first (old : m 308 = 265) :
    ∃ a, Checked (win 310 10) disturb m a touched ∧
      a 308 = -91 ∧ a 129 = -3 ∧ a 257 = -91 ∧ a 212 = -7 ∧
      a 105 = 0 ∧ a 245 = 0 ∧ a 22 = 265 := by
  refine ⟨_, ⟨?_, ?_, rfl⟩, ?_⟩
  · simp [disturb, safeBlock, safeOp, lower, Op.instruction, Op.eval, Finsupp.update_apply,
      memoryAddresses, operands, old, win]
    decide
  · simp [disturb, writesIn, lower, Op.writeAddress, Op.eval, Finsupp.update_apply, touched]
  · simp [disturb, evalBlock, lower, Op.eval, Finsupp.update_apply, old]

theorem second (saved : u 22 = 265) :
    ∃ b, Checked (win 310 10) deliver u b touched ∧ b 308 = 265 ∧ b 129 = 309 ∧
      b 257 = u 257 ∧ b 212 = u 212 ∧ b 105 = u 105 ∧ b 245 = u 245 ∧
      b 217 = 309 ∧ b 309 = -41 ∧ b 225 = 310 := by
  refine ⟨_, ⟨?_, ?_, rfl⟩, ?_⟩
  · simp [deliver, safeBlock, safeOp, lower, Op.instruction, Op.eval, Finsupp.update_apply,
      memoryAddresses, operands, saved, win]
    decide
  · simp [deliver, writesIn, lower, Op.writeAddress, Op.eval, Finsupp.update_apply, touched]
  · simp [deliver, evalBlock, lower, Op.eval, Finsupp.update_apply, saved]

theorem guest_placed (hand : Handoff P 265 outer s z) (site : At P z.pc (code (block guest) z.pc)) :
    ∃ b, Paid P guest 310 10 touched z b ∧ SwitchEnds (block guest) z 308 answer b ∧
      b.mem 257 = -91 ∧ b.mem 212 = -7 ∧ b.mem 105 = 0 ∧ b.mem 245 = 0 ∧
      b.mem 217 = 309 ∧ b.mem 225 = 310 ∧ b.mem 309 = -41 ∧
      ∀ a ∈ (run P 10 z).support, a.mem 308 = -91 ∧ a.mem 129 = -3 := by
  obtain ⟨live, _, front, old, _⟩ := hand.layout
  change z.mem 129 = 309 at front
  change z.mem 308 = 265 at old
  obtain ⟨u, h, temp, lost, dead, junk, one, two, saved⟩ := first old
  obtain ⟨v, g, cell, free, anchor, cursor, left, right, row, data, stop⟩ := second saved
  unfold code at site
  rw [fixed] at site
  obtain ⟨b, paid, eq⟩ := placed (os := guest) (h.append g) live site
  subst v
  refine ⟨b, paid, ⟨paid.live, ?_, ⟨free.trans front.symm, ?_⟩, ?_⟩, anchor.trans dead,
    cursor.trans junk, left.trans one, right.trans two, row, stop, data, ?_⟩
  · rw [finish, size, paid.next]
  · intro j lo lt
    by_cases atEnd : j = 308
    · subst j
      exact cell.trans old.symm
    · exact paid.frame _ (by simp [touched]; omega)
  · refine ⟨309, 310, row, stop, by decide, by decide, by decide, ?_, ?_⟩
    · intro i
      fin_cases i
      exact data
    · intro i hi
      exact (paid.frame _ (by simp [touched]; omega)).trans (hand.clean i ((by decide :
        top 265 outer + 1 ≤ 310).trans hi))
  · have loc : Guest.Placed P z.pc (image disturb) := by
      have same : image guest = image disturb ++ image deliver := rfl
      rw [same] at site
      exact Compile.placed_left site
    obtain ⟨a, pre, mem⟩ := placed h live loc
    intro w hw
    change w ∈ (run P disturb.length z).support at hw
    rw [pre.run_eq, PMF.mem_support_pure_iff] at hw
    subst w
    rw [mem]
    exact ⟨temp, lost⟩

#print axioms guest
#print axioms first
#print axioms second
#print axioms guest_placed

end Boundary
end CVPRelease.TurnStack
