import ExactCVP.ReleaseHotFramesTrace

/-! # The live high intervals and exact footprints of the four blocks -/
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

variable {m n F H q w B C i j : ℕ} {tag : Coeff n} {P : Program} {s a z u b t : State}
    {L R : Slot} {e : Exit (Pair n)} {d : Frame}

/-- Both exit transfers and pops leave all high memory alone. -/
theorem Frame.above {i : ℕ} (hi : 258 ≤ i) : i ∉ d.takeWrites := by
  rw [Frame.takeWrites, Finset.mem_union]
  exact not_or.mpr ⟨outside (by omega), pop_high hi⟩

namespace Receipt

variable (h : Receipt L R P s m F H q w B C tag e a z u b t i j)
include h

/-- Each comparison ends at that particular execution's frontier. In
particular G is read at the first return, before 225 has been assigned. -/
theorem high :
    free u.mem = free z.mem ∧
    (∀ r, 265 ≤ r → r < F+18 → e.state.mem r = a.mem r) ∧
    (∀ r, 265 ≤ r → r < free z.mem → e.state.mem r = z.mem r) ∧
    (∀ r, 265 ≤ r → r < free z.mem+8 → e.state.mem r = b.mem r) ∧
    (∀ r, 258 ≤ r → e.state.mem r = t.mem r) := by
  have next : free u.mem = free z.mem :=
    congrArg Int.toNat (h.leaveLeft.frame 248 (left_legal.ports_free (.inr (.inr rfl))))
  have last (r : ℕ) (lo : 258 ≤ r) := h.leaveRight.frame r (Frame.above lo)
  have rightKeep (r : ℕ) (lo : 265 ≤ r) (lt : r < free z.mem+8) : e.state.mem r = b.mem r :=
    (last r (by omega)).trans (h.rightReturn.kept.prior r lo (by omega))
  have afterLeft (r : ℕ) (lo : 265 ≤ r) (lt : r < free z.mem) : e.state.mem r = z.mem r :=
    (rightKeep r lo (by omega)).trans ((h.rightFrame.prior r lo (by omega)).trans
      (h.leaveLeft.frame r (Frame.above (by omega))))
  exact ⟨next, fun r lo lt =>
    (afterLeft r lo (lt.trans_le h.leftReturn.array.le)).trans (h.leftReturn.kept.prior r lo lt),
    afterLeft, rightKeep, last⟩

/-- Both physical frame snapshots are still resident, including both
copies of the unrestricted signed parent. -/
theorem frames :
    WordsAt e.state.mem F (s.mem 257 :: Spill.snapshot left.regs a.mem) ∧
    WordsAt e.state.mem (free z.mem) (s.mem 257 :: Spill.snapshot right.regs b.mem) := by
  obtain ⟨eq, l, _, r, _⟩ := h.high
  obtain ⟨_, _, first⟩ := h.leftStart.pushed
  obtain ⟨_, _, second⟩ := h.rightFrame.pushed
  have low := first.high
  have hi := second.high
  rw [← eq]
  constructor
  · apply wordsAt_cons.mpr
    refine ⟨h.links.2.2.2.2.1, Spill.saved_iff.mp ?_⟩
    intro k hk
    have bound : k < 17 := hk
    exact (l (F+1+k) (by omega) (by omega)).trans ((first.words k hk).trans
      (first.bank left_legal.valid (List.getElem_mem hk)).symm)
  · apply wordsAt_cons.mpr
    refine ⟨h.links.2.2.2.2.2, Spill.saved_iff.mp ?_⟩
    intro k hk
    have bound : k < 7 := hk
    exact (r (free u.mem+1+k) (by omega) (by omega)).trans ((second.words k hk).trans
      (second.bank right_legal.valid (List.getElem_mem hk)).symm)

/-- Real library contracts from the exact memories appearing in the trace. -/
theorem library :
    Runs (win H w) left.put s.mem 61 (left.putWrites F) (fun v => v = a.mem) ∧
    PrefixIn left.put s.mem 61 (left.putWrites F) ∧
    Runs (win H w) left.take z.mem 61 left.takeWrites (fun v => v = u.mem) ∧
    PrefixIn left.take z.mem 61 left.takeWrites ∧
    Runs (win H w) right.put u.mem 32 (right.putWrites (free u.mem)) (fun v => v = b.mem) ∧
    PrefixIn right.put u.mem 32 (right.putWrites (free u.mem)) ∧
    Runs (win H w) right.take t.mem 31 right.takeWrites (fun v => v = e.state.mem) ∧
    PrefixIn right.take t.mem 31 right.takeWrites :=
  ⟨h.enterLeft.library, h.enterLeft.written, h.leaveLeft.library, h.leaveLeft.written,
    h.enterRight.library, h.enterRight.written, h.leaveRight.library, h.leaveRight.written⟩

end Receipt

#print axioms Receipt.high
#print axioms Receipt.frames
#print axioms Receipt.library

end CVPRelease.HotFrames
