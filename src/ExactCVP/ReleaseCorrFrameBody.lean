import ExactCVP.ReleaseCorrFrameScore

/-! # Reloading the descriptor, committing the winner and re-entering the gate -/

namespace CVPRelease.CorrFrame.Arena

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (writeTarget)

variable (a : Arena)

private theorem reloadFirst : a.Checks 89 [
    .add 4 26 27, .const 5 1, .load 18 4, .add 4 4 5, .load 19 4, .add 4 4 5,
    .load 20 4, .add 4 4 5, .load 21 4, .add 4 4 5] := by
  simp only [checks_cons, checks_nil, and_true, Nat.reduceAdd]
  repeat' apply And.intro
  all_goals
    apply Rule.direct rfl
    intro u fixed pre
    simp [need, reload, FasterSVP.RAM.Instr.exec, Finsupp.update_apply,
      fixed.table, fixed.len] at pre ⊢
  all_goals
    first
    | omega
    | rw [show (u 4).toNat = a.base+a.N+1 by omega, fixed.cols]; omega

private theorem reloadLast : a.Checks 99 [
    .load 22 4, .add 4 4 5, .load 23 4, .add 4 4 5, .load 24 4, .add 4 4 5, .load 25 4] := by
  simp only [checks_cons, checks_nil, and_true, Nat.reduceAdd]
  repeat' apply And.intro
  all_goals
    apply Rule.direct rfl
    intro u fixed pre
    simp [need, reload, commit, FasterSVP.RAM.Instr.exec, Finsupp.update_apply] at pre ⊢
    first
    | omega
    | rw [show (u 4).toNat = a.base+a.N+4 by omega, fixed.dst]; omega
    | rw [show (u 4).toNat = a.base+a.N+6 by omega, fixed.cp]; omega

theorem reloadChecks : a.Checks 89 (Input.raiseProgram CVP.ResidentRestore.code) :=
  a.reloadFirst.append a.reloadLast

private theorem commitHead : a.Checks 106 [
    .const 1 1, .const 7 0, .add 0 19 7, .mul 4 3 19, .add 4 4 22,
    .jmpPos 0 113, .jmpPos 1 119, .sub 0 0 1, .add 5 4 0, .load 5 5, .add 6 24 0] := by
  simp only [checks_cons, checks_nil, and_true, Nat.reduceAdd]
  repeat' apply And.intro
  all_goals
    apply Rule.direct rfl
    intro u _ pre
    simp only [FasterSVP.RAM.Instr.exec]
    try split
  all_goals simp [need, commit, Finsupp.update_apply] at pre ⊢
  all_goals omega

private theorem commitStore : a.Rule 117 (.store 6 5) := by
  intro u _ pre
  have low := a.low
  have room := a.room
  have high := a.high
  simp [need, commit] at pre
  have lo : a.cp ≤ (u 6).toNat := by omega
  have hi : (u 6).toNat < a.cp + a.n := by omega
  constructor
  · intro d hit
    simp only [writeTarget, Option.some.injEq] at hit
    exact mem_body.mpr (.inr (.inr (.inr (.inr (hit ▸ And.intro lo hi)))))
  · simp (disch := omega) [need, commit, FasterSVP.RAM.Instr.exec,
      Finsupp.update_apply, ite_eq_right]
    omega

private theorem commitBack : a.Rule 118 (.jmpPos 1 111) := by
  apply Rule.direct rfl
  intro u _ pre
  simp [need, commit] at pre
  simp [FasterSVP.RAM.Instr.exec, pre.2.2.2.1, need, commit]
  omega

theorem commitChecks : a.Checks 106 (Input.raiseProgram (CVP.ResidentCommit.code 106)) := by
  have tail : a.Checks 117 [.store 6 5, .jmpPos 1 111] :=
    checks_cons.mpr ⟨a.commitStore, checks_cons.mpr ⟨a.commitBack, checks_nil⟩⟩
  exact a.commitHead.append tail

private theorem finalBranch : a.Checks 119 [.jmpPos 3 0] := by
  refine checks_cons.mpr ⟨Rule.direct rfl ?_, checks_nil⟩
  intro u _ pre
  simp only [FasterSVP.RAM.Instr.exec]
  split
  · simp [need, gate, commit] at pre ⊢
    exact ⟨pre.1, pre.2.1⟩
  · simp [need]

/-- Definitional equality ties the instruction proofs to the imported
120-instruction body, including every literal and jump target. -/
theorem checked : a.Checks 0 (Correction.code 0) :=
  ((((a.gateChecks.append a.generateChecks).append a.batchChecks).append
    a.reloadChecks).append a.commitChecks).append a.finalBranch

end CVPRelease.CorrFrame.Arena

#print axioms CVPRelease.CorrFrame.Arena.reloadChecks
#print axioms CVPRelease.CorrFrame.Arena.commitChecks
#print axioms CVPRelease.CorrFrame.Arena.checked
