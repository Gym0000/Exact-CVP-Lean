import ExactCVP.ReleaseCorrFrameRules

/-! # Store proofs for the fuel gate and descending candidate generator -/

namespace CVPRelease.CorrFrame.Arena

open LinftySVP.Algorithm (Memory)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (writeTarget)

variable (a : Arena)

private theorem gateHead : a.Checks 0 [
    .add 4 26 27, .const 5 8, .add 4 4 5, .load 5 4, .jmpPos 5 7,
    .const 3 (-1), .jmpPos 27 120, .const 1 1, .sub 5 5 1] := by
  simp only [checks_cons, checks_nil, and_true, Nat.reduceAdd]
  repeat' apply And.intro
  all_goals
    apply Rule.direct rfl
    intro u fixed pre
    simp only [FasterSVP.RAM.Instr.exec]
    try split
  all_goals
    simp [need, gate, Finsupp.update_apply, fixed.table, fixed.len] at pre ⊢
  all_goals omega

theorem gateChecks : a.Checks 0 (Input.raiseProgram (CVP.ResidentFuel.gate 0)) := by
  have last : a.Rule 9 (.store 4 5) := by
    intro u _ pre
    have low := a.low
    simp [need, gate] at pre
    have ptr : u 4 = ↑(a.base+a.N+8) := by omega
    simp only [writeTarget, FasterSVP.RAM.Instr.exec, ptr, Int.toNat_natCast]
    simp [mem_body, need, gate, Finsupp.update_apply]
    omega
  exact (a.gateHead.append (q := _) (r := [.store 4 5])
    (checks_cons.mpr ⟨last, checks_nil⟩))

private theorem generatorHead : a.Checks 10 [
    .mul 0 27 19, .const 1 1, .jmpPos 0 14, .jmpPos 1 25, .sub 0 0 1] := by
  simp only [checks_cons, checks_nil, and_true, Nat.reduceAdd]
  repeat' apply And.intro
  all_goals
    apply Rule.direct rfl
    intro u fixed pre
    simp only [FasterSVP.RAM.Instr.exec]
    try split
  all_goals
    simp [need, gate, generate, produce, Finsupp.update_apply, fixed.len] at pre ⊢
  all_goals first | omega | (rw [pre.1, ← Nat.cast_mul]; omega)

private theorem generatorArithmetic : a.Checks 15 [
    .emod 2 0 19, .add 3 24 2, .load 4 3, .add 5 25 0,
    .load 6 5, .add 6 6 6, .sub 4 4 6, .add 7 22 0] := by
  simp only [checks_cons, checks_nil, and_true, Nat.reduceAdd]
  repeat' apply And.intro
  all_goals
    apply Rule.direct rfl
    intro u _ pre
    simp [need, generate, FasterSVP.RAM.Instr.exec, Finsupp.update_apply] at pre ⊢
    omega

private theorem generatorStore : a.Rule 23 (.store 7 4) := by
  intro u _ pre
  have low := a.low
  have room := a.room
  simp [need, generate] at pre
  have lo : a.dst ≤ (u 7).toNat := by omega
  have hi : (u 7).toNat < a.dst + a.N*a.n := by omega
  constructor
  · intro d hit
    simp only [writeTarget, Option.some.injEq] at hit
    exact mem_body.mpr (.inr (.inr (.inr (.inl (hit ▸ And.intro lo hi)))))
  · simp [need, generate, FasterSVP.RAM.Instr.exec, Finsupp.update_apply]
    split_ifs <;> omega

private theorem generatorBack : a.Rule 24 (.jmpPos 1 12) := by
  apply Rule.direct rfl
  intro u _ pre
  simp [need, generate] at pre
  simp [FasterSVP.RAM.Instr.exec, pre.2.1, need, generate]
  omega

theorem generateChecks : a.Checks 10 (Input.raiseProgram (CVP.ResidentGenerate.code 10)) := by
  have tail : a.Checks 23 [.store 7 4, .jmpPos 1 12] :=
    checks_cons.mpr ⟨a.generatorStore, checks_cons.mpr ⟨a.generatorBack, checks_nil⟩⟩
  exact (a.generatorHead.append a.generatorArithmetic).append tail

end CVPRelease.CorrFrame.Arena

#print axioms CVPRelease.CorrFrame.Arena.gateChecks
#print axioms CVPRelease.CorrFrame.Arena.generateChecks
