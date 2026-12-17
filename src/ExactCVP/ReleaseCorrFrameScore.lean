import ExactCVP.ReleaseCorrFrameFirst

/-! # The scorer, score cursor and first-minimum scan -/

namespace CVPRelease.CorrFrame.Arena

open LinftySVP.Algorithm (Memory Instr Program)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (writeTarget)

/-- A section confined to scratch below the cursor. Its branches may
also target the section's one-past-the-end address. -/
private def scratch (lo hi : ℕ) : Instr → Bool
  | .jmpPos _ t => decide (lo ≤ t ∧ t ≤ hi)
  | .store .. => false
  | i => (writeTarget 0 i).all fun d => decide (d < 17)

private theorem scratch_step {lo hi p : ℕ} {i : Instr} (ok : scratch lo hi i = true)
    (low : lo ≤ p) (high : p < hi) (u : Memory) :
    (∀ d, writeTarget u i = some d → d < 17) ∧
    lo ≤ (i.exec p u).1 ∧ (i.exec p u).1 ≤ hi ∧
    ∀ j, 17 ≤ j → (i.exec p u).2 j = u j := by
  cases i <;> simp [scratch, writeTarget, FasterSVP.RAM.Instr.exec] at ok ⊢
  all_goals
    first
    | omega
    | (split <;> omega)
    | (refine ⟨ok, by omega, by omega, ?_⟩
       intro j hj
       rw [Function.update_of_ne (by omega)])

variable (a : Arena)

private theorem scratchChecks {lo hi : ℕ} {q : Program}
    (size : lo+q.length = hi) (ok : q.all (scratch lo hi) = true)
    (keep : ∀ p r, lo ≤ p → p < hi → lo ≤ r → r ≤ hi → ∀ u v : Memory,
      (∀ j, 17 ≤ j → v j = u j) → a.need p u → a.need r v) : a.Checks lo q := by
  intro j i get u _ pre
  have lt := (List.getElem?_eq_some_iff.mp get).choose
  have good := List.all_eq_true.mp ok i (List.mem_of_getElem? get)
  obtain ⟨dest, low, high, same⟩ := scratch_step (p := lo+j) good (by omega) (by omega) u
  refine ⟨fun d hit => mem_body.mpr (.inl ?_), keep _ _ (by omega) (by omega) low high _ _ same pre⟩
  have := dest d hit
  omega

private theorem setup : a.Checks 25 [
    .const 28 1, .const 29 0, .add 17 26 29, .add 24 27 29, .jmpPos 24 31, .jmpPos 28 70] := by
  simp only [checks_cons, checks_nil, and_true, Nat.reduceAdd]
  repeat' apply And.intro
  all_goals
    apply Rule.direct rfl
    intro u fixed pre
    simp only [FasterSVP.RAM.Instr.exec]
    try split
  all_goals simp [need, produce, Finsupp.update_apply, fixed.table, fixed.len] at pre ⊢
  all_goals omega

private theorem scoring : a.Checks 31 ([
    .add 8 18 29, .add 9 19 29, .add 10 20 29, .add 11 21 29, .add 12 22 29, .add 13 23 29] ++
    Input.raiseProgram (CVPBase.Distance.Rows.code 37)) := by
  apply a.scratchChecks (hi := 65) rfl rfl
  intro p r hp hp' hr hr' u v same pre
  simp (disch := omega) only [need, produce, ite_eq_right, ite_eq_left, same] at pre ⊢
  exact pre

private theorem scoreStore : a.Rule 65 (.store 17 14) := by
  intro u _ pre
  have low := a.low
  simp [need, produce] at pre
  have lo : a.base ≤ (u 17).toNat := by omega
  have hi : (u 17).toNat < a.base + a.N := by omega
  constructor
  · intro d hit
    simp only [writeTarget, Option.some.injEq] at hit
    exact mem_body.mpr (.inr (.inl (hit ▸ And.intro lo hi)))
  · simp (disch := omega) [need, produce, FasterSVP.RAM.Instr.exec, Finsupp.update_apply, ite_eq_right]
    exact pre

private theorem advance : a.Checks 66 [
    .add 17 17 28, .add 22 22 19, .sub 24 24 28, .jmpPos 28 29] := by
  simp only [checks_cons, checks_nil, and_true, Nat.reduceAdd]
  repeat' apply And.intro
  all_goals
    apply Rule.direct rfl
    intro u _ pre
    simp only [FasterSVP.RAM.Instr.exec]
    try split
  all_goals simp [need, produce, Finsupp.update_apply] at pre ⊢
  all_goals omega

private theorem producerChecks :
    a.Checks 25 (Input.raiseProgram (CVPBase.Selection.Batch.producer 25)) := by
  have terminal : a.Checks 65 [.store 17 14] :=
    checks_cons.mpr ⟨a.scoreStore, checks_nil⟩
  exact ((a.setup.append a.scoring).append terminal).append a.advance

private theorem scanChecks :
    a.Checks 70 (Input.raiseProgram (CVPBase.Selection.Finish.code 70)) := by
  apply a.scratchChecks (hi := 89) rfl rfl
  intro p r _ _ hr hr' u v _ _
  rcases lt_or_eq_of_le hr' with lt | rfl
  · simp (disch := omega) only [need, ite_eq_right, ite_eq_left]
  · simp [need, reload]

theorem batchChecks : a.Checks 25 (Input.raiseProgram (CVPBase.Selection.Batch.code 25)) :=
  a.producerChecks.append a.scanChecks

end CVPRelease.CorrFrame.Arena

#print axioms CVPRelease.CorrFrame.Arena.batchChecks
