import ExactCVP.ReleaseCorrBatchWitness

/-! # Physical regression cases with nonzero placement and dirty memory -/

namespace CVPRelease.CorrBatch

open LinftySVP.Algorithm (State run)
open LinftySVP.Algorithm.Structured (At)
open Spec (Coeff Basis)
open CVP.FixedMoves (correct index move advance chosen chosen_spec)
open CVPBase.Distance (squared)

private noncomputable def unitMatrix : Basis 1 1 := Matrix.of fun _ _ => 1
private def row (z : ℤ) : Coeff 1 := fun _ => z
private def roots : List (Coeff 1) := [row (-2), row (-4), row (-1), row (-2)]

private theorem moved (x : Coeff 1)
    (lt : squared unitMatrix 0 (move x (row (-1))) < squared unitMatrix 0 x) :
    index unitMatrix 0 [row (-1)] x ≠ 0 ∧
    advance unitMatrix 0 [row (-1)] x = move x (row (-1)) := by
  have spec := chosen_spec unitMatrix 0 [row (-1)] x
  have nz : index unitMatrix 0 [row (-1)] x ≠ 0 :=
    fun h => lt.not_ge (spec.stop.mp h _ (by simp))
  have bound := (List.getElem?_eq_some_iff.mp spec.found).choose
  simp only [List.length_cons, List.length_nil] at bound
  have first : index unitMatrix 0 [row (-1)] x = 1 := by omega
  exact ⟨nz, by rw [advance, chosen, first]; rfl⟩

private theorem mixed_values :
    CVP.NearTable.survivors unitMatrix 0 [row (-1)] roots 2 = [row 0, row (-1), row 0] := by
  have zero : index unitMatrix 0 [row (-1)] (row 0) = 0 := by
    apply (chosen_spec ..).stop.mpr
    intro y _
    simp [squared, unitMatrix, row, sq_nonneg]
  have tie : index unitMatrix 0 [row (-1)] (row (-1)) = 0 := by
    apply (chosen_spec ..).stop.mpr
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> norm_num [squared, unitMatrix, move, row]
  obtain ⟨nz₂, next₂⟩ := moved (row (-2)) (by norm_num [squared, unitMatrix, move, row])
  obtain ⟨nz₄, next₄⟩ := moved (row (-4)) (by norm_num [squared, unitMatrix, move, row])
  have two : advance unitMatrix 0 [row (-1)] (row (-2)) = row 0 := by
    rw [next₂]; funext i; norm_num [row, move]
  have four : advance unitMatrix 0 [row (-1)] (row (-4)) = row (-2) := by
    rw [next₄]; funext i; norm_num [row, move]
  simp [CVP.NearTable.survivors, roots, correct, zero, tie, nz₂, nz₄, two, four]

/-- Four actual visits with a move of -1 and cap two. The first and
last -2 become 0, -4 improves twice and is discarded, and the tie at
-1 keeps its sign. Output precedes input and the last slot stays dirty. -/
theorem mixed_batch (f : ℕ → ℤ) :
    let P := List.replicate 11 (.halt : LinftySVP.Algorithm.Instr) ++ program 11
    ∃ s z : State, ∃ k, s.pc = 11 ∧ s.time = 19 ∧ s.peak = 0 ∧
      s.mem 262 = -2 ∧ s.mem 263 = -4 ∧ s.mem 264 = -1 ∧ s.mem 265 = -2 ∧
      s.mem 276 = f 276 ∧ s.mem 277 = f 277 ∧ run P k s = PMF.pure z ∧
      z.pc = 184 ∧ z.halted = false ∧ z.mem 28 = 2 ∧ z.mem 107 = 3 ∧
      z.mem 258 = 0 ∧ z.mem 259 = -1 ∧ z.mem 260 = 0 ∧
      ∀ j ≤ k, ∀ y ∈ (run P j s).support, y.mem 261 = f 261 := by
  intro P
  have place : At P 11 (program 11) := Correction.at_pad _ _
  have buf : Buffers 266 262 258 roots.length 1 :=
    ⟨by decide, le_rfl, by decide, by decide, .inr (by decide)⟩
  obtain ⟨s, z, k, pc, clock, peak, _, prior, _, work, r⟩ :=
    dirty_batch place unitMatrix 0 (row 79) [row (-1)] roots 2 19 0 buf f
  have data : Rows z.mem 258 (CVP.NearTable.survivors unitMatrix 0 [row (-1)] roots 2) :=
    r.output
  have num : z.mem 107 = ↑(CVP.NearTable.survivors unitMatrix 0 [row (-1)] roots 2).length :=
    r.after.count
  rw [mixed_values] at data num
  refine ⟨s, z, k, pc, clock, peak, r.input 0 _ rfl 0, r.input 1 _ rfl 0,
    r.input 2 _ rfl 0, r.input 3 _ rfl 0, work 276 le_rfl (by decide),
    work 277 (by decide) (by decide), r.law, by rw [r.pc, pc], r.live, r.ready.fuel,
    num, data 0 _ rfl 0, data 1 _ rfl 0, data 2 _ rfl 0, ?_⟩
  intro j hj y hy
  apply (r.unused j hj y hy 261 ?_ (by decide)).trans
  · exact prior 261 (by decide) (by decide) (.inr (by decide)) (.inl (by decide))
  · change 258 + (CVP.NearTable.survivors unitMatrix 0 [row (-1)] roots 2).length*1 ≤ 261
    rw [mixed_values]
    decide

/-- Zero coordinates permit an arbitrary runtime count at base 258.
Both buffers have length zero and may share their one-past cursor. -/
theorem zero_columns (N cap : ℕ) (f : ℕ → ℤ) :
    let P := List.replicate 23 (.halt : LinftySVP.Algorithm.Instr) ++ program 23
    ∃ s z : State, ∃ k, s.pc = 23 ∧ s.mem 101 = ↑N ∧
      run P k s = PMF.pure z ∧ z.pc = 196 ∧ z.halted = false ∧
      z.mem 28 = ↑(cap+1) ∧ z.mem 107 = ↑N ∧ z.mem 105 = 258 ∧ z.mem 106 = 258 := by
  intro P
  let xs : List (Coeff 0) := List.replicate N 0
  have place : At P 23 (program 23) := Correction.at_pad _ _
  have buf : Buffers 258 258 258 xs.length 0 :=
    ⟨le_rfl, le_rfl, by simp, by simp, .inl (by simp)⟩
  obtain ⟨s, z, k, pc, _, _, _, _, _, _, r⟩ :=
    dirty_batch place (0 : Basis 0 0) 0 0 [] xs (cap+1) 0 0 buf f
  obtain ⟨num, left, right, _, _⟩ := r.zero_dimension rfl (Nat.succ_pos _)
  exact ⟨s, z, k, pc, by simpa [xs] using r.args.length, r.law, by rw [r.pc, pc],
    r.live, r.ready.fuel, by simpa [xs] using num, left, right⟩

end CVPRelease.CorrBatch
#print axioms CVPRelease.CorrBatch.mixed_batch
#print axioms CVPRelease.CorrBatch.zero_columns
