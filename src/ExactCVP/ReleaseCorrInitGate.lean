import ExactCVP.ReleaseCorrInitInvariant

/-! # Store safety for fuel and generated candidates -/

namespace CVPRelease.CorrInit

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (writeTarget)

namespace Frame

variable {e b N j : ℕ}

theorem jump_iff {d a : ℕ} :
    Valid e b N j (.jmpPos d (e+a)) ↔
    ∀ u, Core b N u → Inv b N j u →
      (0 < u d → Inv b N a u) ∧ (¬0 < u d → Inv b N (j+1) u) := by
  unfold Valid
  refine forall_congr' fun u => forall_congr' fun _ => forall_congr' fun _ => ?_
  by_cases h : 0 < u d <;> simp [FasterSVP.RAM.Instr.exec, h, writeTarget, Nat.add_assoc]

theorem gate (e b N : ℕ) :
    Segment e b N 0 [
      .add 4 26 27, .const 5 8, .add 4 4 5, .load 5 4,
      .jmpPos 5 (e+7), .const 3 (-1), .jmpPos 27 (e+120),
      .const 1 1, .sub 5 5 1, .store 4 5] := by
  simp only [Segment, Nat.reduceAdd, and_true, jump_iff]
  repeat' apply And.intro
  all_goals
    intro v h pre
    have := h.low
    have := h.table
    have := h.count
    simp [Inv, initial, FasterSVP.RAM.Instr.exec, writeTarget, Finsupp.update_apply,
      Allowed, Nat.add_assoc] at pre ⊢
  all_goals omega

theorem generate (e b N : ℕ) :
    Segment e b N 10 [
      .mul 0 27 19, .const 1 1, .jmpPos 0 (e+14), .jmpPos 1 (e+25),
      .sub 0 0 1, .emod 2 0 19, .add 3 24 2, .load 4 3,
      .add 5 25 0, .load 6 5, .add 6 6 6, .sub 4 4 6,
      .add 7 22 0, .store 7 4, .jmpPos 1 (e+12)] := by
  simp only [Segment, Nat.reduceAdd, and_true, jump_iff]
  repeat' apply And.intro
  all_goals
    intro v h pre
    have := h.low
    simp [Inv, initial, batch, FasterSVP.RAM.Instr.exec, writeTarget, Finsupp.update_apply,
      Allowed, Nat.add_assoc] at pre ⊢
  all_goals omega

end Frame

#print axioms Frame.gate
#print axioms Frame.generate

end CVPRelease.CorrInit
