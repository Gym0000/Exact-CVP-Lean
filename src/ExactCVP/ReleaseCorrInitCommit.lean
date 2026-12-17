import ExactCVP.ReleaseCorrInitBatch

/-! # Restoring the saved pointers and committing the winning row -/

namespace CVPRelease.CorrInit

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (writeTarget)

namespace Frame

theorem restore (e b N : ℕ) :
    Segment e b N 89 [
      .add 4 26 27, .const 5 1,
      .load 18 4, .add 4 4 5, .load 19 4, .add 4 4 5,
      .load 20 4, .add 4 4 5, .load 21 4, .add 4 4 5,
      .load 22 4, .add 4 4 5, .load 23 4, .add 4 4 5,
      .load 24 4, .add 4 4 5, .load 25 4] := by
  simp only [Segment, Nat.reduceAdd, and_true]
  repeat' apply And.intro
  all_goals
    intro v h pre
    have := h.table
    have := h.count
    simp [Inv, finalPhase, FasterSVP.RAM.Instr.exec, writeTarget, Finsupp.update_apply,
      Allowed, Nat.add_assoc] at pre ⊢
  all_goals
    first
    | omega
    | rw [show (v 4).toNat = b+N+4 by omega]; have := h.coeff; omega
    | rw [show (v 4).toNat = b+N+6 by omega]; have := h.point; omega

theorem commit (e b N : ℕ) :
    Segment e b N 106 [
      .const 1 1, .const 7 0, .add 0 19 7, .mul 4 3 19, .add 4 4 22,
      .jmpPos 0 (e+113), .jmpPos 1 (e+119), .sub 0 0 1, .add 5 4 0,
      .load 5 5, .add 6 24 0, .store 6 5, .jmpPos 1 (e+111), .jmpPos 3 (e+0)] := by
  simp only [Segment, Nat.reduceAdd, and_true, jump_iff]
  repeat' apply And.intro
  all_goals
    intro v h pre
    have := h.low
    simp [Inv, finalPhase, initial, FasterSVP.RAM.Instr.exec, writeTarget, Finsupp.update_apply,
      Allowed, Nat.add_assoc] at pre ⊢
  all_goals omega

/-- All 120 instructions, including both returns and the correction back edge. -/
theorem full (e b N : ℕ) : Segment e b N 0 (Correction.code e) :=
  (gate e b N).append ((generate e b N).append ((scores e b N).append
    ((restore e b N).append (commit e b N))))

end Frame

#print axioms Frame.full

end CVPRelease.CorrInit
