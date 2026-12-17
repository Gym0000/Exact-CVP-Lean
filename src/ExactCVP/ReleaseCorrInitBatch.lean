import ExactCVP.ReleaseCorrInitGate

/-! # The score producer and scanner preserve the gap below the scores -/

namespace CVPRelease.CorrInit

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (writeTarget)

namespace Frame

theorem start (e b N : ℕ) :
    Segment e b N 25 [
      .const 28 1, .const 29 0, .add 17 26 29, .add 24 27 29,
      .jmpPos 24 (e+31), .jmpPos 28 (e+70)] := by
  simp only [Segment, Nat.reduceAdd, and_true, jump_iff]
  repeat' apply And.intro
  all_goals
    intro v h pre
    have := h.table
    have := h.count
    simp [Inv, batch, FasterSVP.RAM.Instr.exec, writeTarget, Finsupp.update_apply,
      Allowed, Nat.add_assoc] at pre ⊢
  all_goals omega

theorem beginRows (e b N : ℕ) :
    Segment e b N 31 [
      .add 8 18 29, .add 9 19 29, .add 10 20 29, .add 11 21 29,
      .add 12 22 29, .add 13 23 29,
      .const 14 0, .const 15 1, .const 16 0, .jmpPos 8 (e+42), .jmpPos 15 (e+65),
      .add 0 9 16, .add 1 10 16, .add 2 12 16, .load 3 11] := by
  simp only [Segment, Nat.reduceAdd, and_true, jump_iff]
  repeat' apply And.intro
  all_goals
    intro v _ pre
    simp [Inv, batch, FasterSVP.RAM.Instr.exec, writeTarget, Finsupp.update_apply,
      Allowed, Nat.add_assoc] at pre ⊢
  all_goals omega

theorem dot (e b N : ℕ) :
    Segment e b N 46 [
      .const 4 0, .const 5 1, .sub 4 4 3,
      .jmpPos 0 (e+52), .mul 4 4 4, .jmpPos 5 (e+60),
      .load 6 1, .load 7 2, .mul 6 6 7, .add 4 4 6,
      .add 1 1 5, .add 2 2 5, .sub 0 0 5, .jmpPos 5 (e+49)] := by
  simp only [Segment, Nat.reduceAdd, and_true, jump_iff]
  repeat' apply And.intro
  all_goals
    intro v _ pre
    simp [Inv, batch, FasterSVP.RAM.Instr.exec, writeTarget, Finsupp.update_apply,
      Allowed, Nat.add_assoc] at pre ⊢
  all_goals omega

theorem endRows (e b N : ℕ) :
    Segment e b N 60 [
      .add 14 14 4, .add 10 10 13, .add 11 11 15, .sub 8 8 15, .jmpPos 15 (e+40),
      .store 17 14, .add 17 17 28, .add 22 22 19, .sub 24 24 28, .jmpPos 28 (e+29)] := by
  simp only [Segment, Nat.reduceAdd, and_true, jump_iff]
  repeat' apply And.intro
  all_goals
    intro v h pre
    have := h.low
    simp [Inv, batch, FasterSVP.RAM.Instr.exec, writeTarget, Finsupp.update_apply,
      Allowed, Nat.add_assoc] at pre ⊢
  all_goals omega

theorem scan (e b N : ℕ) :
    Segment e b N 70 [
      .const 7 0, .add 0 27 7, .add 1 26 7,
      .const 6 1, .const 7 0, .load 2 1, .add 3 1 7,
      .sub 0 0 6, .jmpPos 0 (e+80), .jmpPos 6 (e+88),
      .add 1 1 6, .load 4 1, .sub 5 2 4, .jmpPos 5 (e+85),
      .jmpPos 6 (e+77), .add 2 4 7, .add 3 1 7, .jmpPos 6 (e+77),
      .sub 3 3 26] := by
  simp only [Segment, Nat.reduceAdd, and_true, jump_iff]
  repeat' apply And.intro
  all_goals
    intro v _ _
    simp [Inv, FasterSVP.RAM.Instr.exec, writeTarget, Allowed, Nat.add_assoc]

/-- This is the translated upstream batch at its actual offset, including
all resolved branch targets. The check is by definitional equality. -/
theorem scores (e b N : ℕ) :
    Segment e b N 25 (Input.raiseProgram (CVPBase.Selection.Batch.code (e+25))) :=
  (start e b N).append ((beginRows e b N).append ((dot e b N).append
    ((endRows e b N).append (scan e b N))))

end Frame

#print axioms Frame.scores

end CVPRelease.CorrInit
