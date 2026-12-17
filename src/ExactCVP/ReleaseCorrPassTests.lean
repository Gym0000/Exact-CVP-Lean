import ExactCVP.ReleaseCorrPassBoundary

/-! # Signed physical tests with dirty output and arbitrary incoming clocks -/

namespace CVPRelease.CorrPass

open LinftySVP.Algorithm (Memory State run)
open LinftySVP.Algorithm.Structured (At)
open Spec (Basis Coeff)
open CorrInit (packed_ordered)
open CorrBatch (Rows Buffers)
open CVP.FixedMoves (correct index chosen_spec advance chosen move)
open CVPBase.Distance (squared)

private noncomputable def unitBasis : Basis 1 1 := Matrix.of fun _ _ => 1
private def row (z : ℤ) : Coeff 1 := fun _ => z
private def sample : List (Coeff 1) := [row (-3), row 2, row 4, row (-3)]

private theorem improve (z : ℤ)
    (lt : squared unitBasis 0 (move (row z) (row 1)) < squared unitBasis 0 (row z)) :
    index unitBasis 0 [row 1] (row z) ≠ 0 ∧
    advance unitBasis 0 [row 1] (row z) = row (z-2) := by
  have spec := chosen_spec unitBasis 0 [row 1] (row z)
  have nz : index unitBasis 0 [row 1] (row z) ≠ 0 :=
    fun h => lt.not_ge (spec.stop.mp h _ (by simp))
  have hi := (List.getElem?_eq_some_iff.mp spec.found).choose
  simp only [List.length_cons, List.length_nil] at hi
  have first : index unitBasis 0 [row 1] (row z) = 1 := by omega
  refine ⟨nz, ?_⟩
  rw [advance, chosen, first]
  change move (row z) (row 1) = _
  funext i
  simp [move, row]

private theorem sample_result :
    CleanList.survivors unitBasis 0 [row 1] sample 2 = [row (-3), row 0, row (-3)] := by
  have stable : index unitBasis 0 [row 1] (row (-3)) = 0 := by
    apply (chosen_spec ..).stop.mpr
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> norm_num [squared, unitBasis, row, move]
  have zero : index unitBasis 0 [row 1] (row 0) = 0 := by
    apply (chosen_spec ..).stop.mpr
    intro x _
    simp [squared, unitBasis, row, sq_nonneg]
  obtain ⟨n₂, a₂⟩ := improve 2 (by norm_num [squared, unitBasis, row, move])
  obtain ⟨n₄, a₄⟩ := improve 4 (by norm_num [squared, unitBasis, row, move])
  norm_num at a₂ a₄
  rw [CleanList.survivors_eq]
  simp [CVP.NearTable.survivors, sample, correct, stable, n₂, n₄, a₂, a₄, zero]

/-- At cap two, 4 makes two improvements but gets no confirming pass.
The earlier 2 reaches zero and gets confirmed. Both copies of -3 remain
in order. The unused fourth output word survives every prefix. -/
theorem mixed_test (old : Memory) (clock : ℕ) :
    let P := List.replicate 11 (.halt : LinftySVP.Algorithm.Instr) ++ program 11
    ∃ s z : State, ∃ k, s.pc = 11 ∧ s.time = clock ∧ s.mem 107 = 2 ∧
      s.mem 108 = 262 ∧ s.mem 109 = 4 ∧ s.mem 110 = 258 ∧ s.mem 280 = old 280 ∧
      run P k s = PMF.pure z ∧ z.pc = 245 ∧ z.halted = false ∧ z.mem 28 = 2 ∧
      z.mem 107 = 3 ∧ z.mem 106 = 261 ∧ z.mem 258 = -3 ∧ z.mem 259 = 0 ∧ z.mem 260 = -3 ∧
      ∀ j ≤ k, ∀ w ∈ (run P j s).support, w.mem 261 = old 261 ∧
        w.mem 262 = -3 ∧ w.mem 263 = 2 ∧ w.mem 264 = 4 ∧ w.mem 265 = -3 ∧ w.mem 284 = 1 := by
  intro P
  have place : At P 11 (program 11) := Correction.at_pad _ _
  have buf : Buffers 266 262 258 sample.length 1 :=
    ⟨by decide, le_rfl, le_rfl, by decide, .inr le_rfl⟩
  obtain ⟨s, y, v, z, k, pc, time, _, prior, r⟩ :=
    dirty_pass place unitBasis 0 [row 1] sample (packed_ordered (by decide) 2 1 1 2)
      buf old clock 0
  have h := r.dense
  dsimp only at h
  change z.mem 107 = ↑(CleanList.survivors unitBasis 0 [row 1] sample 2).length ∧
    z.mem 106 = ↑(258+(CleanList.survivors unitBasis 0 [row 1] sample 2).length*1) ∧
    Rows z.mem 258 (CleanList.survivors unitBasis 0 [row 1] sample 2) ∧ _ at h
  rw [sample_result] at h
  have rows := h.2.2.1
  refine ⟨s, z, _, pc, time, r.entry.raw.ports.budget, r.entry.ports.roots,
    r.entry.ports.length, r.entry.ports.dest, prior 280 (by decide) (by decide) (by decide),
    r.law, by rw [r.pc, pc], r.live, r.batch.ready.fuel, h.1, h.2.1,
    rows 0 _ rfl 0, rows 1 _ rfl 0, rows 2 _ rfl 0, ?_⟩
  intro j le w hw
  obtain ⟨roots, moves, _⟩ := r.sources le hw
  refine ⟨((r.retained le hw).unused 261 ?_ (by decide)).trans
    (prior 261 (by decide) (by decide) (by decide)), roots 0 _ rfl 0, roots 1 _ rfl 0,
    roots 2 _ rfl 0, roots 3 _ rfl 0, moves 0 _ rfl 0⟩
  change 258 + (CleanList.survivors unitBasis 0 [row 1] sample 2).length*1 ≤ 261
  rw [sample_result]
  decide

/-- No moves, input before output. At zero cap even stationary points
fail. At positive cap the physical copy preserves signs and duplicates. -/
theorem no_moves_test (old : Memory) (cap : ℕ) :
    ∃ s z : State, ∃ k, s.pc = 0 ∧ run (program 0) k s = PMF.pure z ∧ z.pc = 234 ∧
      z.mem 28 = ↑cap ∧
      (cap = 0 → z.mem 107 = 0 ∧ z.mem 106 = 262 ∧
        ∀ j ≤ k, ∀ w ∈ (run (program 0) j s).support, ∀ i, 262 ≤ i → i < 266 →
          w.mem i = old i) ∧
      (0 < cap → z.mem 107 = 4 ∧ z.mem 106 = 266 ∧
        z.mem 262 = -3 ∧ z.mem 263 = 2 ∧ z.mem 264 = 4 ∧ z.mem 265 = -3) := by
  have buf : Buffers 266 258 262 sample.length 1 :=
    ⟨le_rfl, by decide, by decide, le_rfl, .inl le_rfl⟩
  obtain ⟨s, y, v, z, k, pc, _, _, prior, r⟩ :=
    dirty_pass (At.self (program 0)) unitBasis 0 [] sample (packed_ordered (by decide) cap 1 1 1)
      buf old 0 0
  refine ⟨s, z, _, pc, r.law, by rw [r.pc, pc], r.batch.ready.fuel, ?_, ?_⟩
  · intro zero
    obtain ⟨num, dest, _, keep⟩ := r.zero_cap zero
    refine ⟨num, dest, fun j le w hw i low high => (keep j le w hw i low high).trans ?_⟩
    exact prior i (.inr (by omega)) (.inr low) (.inl (high.trans_le (by change 266 ≤ 279; decide)))
  · intro pos
    obtain ⟨num, dest, output⟩ := r.no_moves pos
    exact ⟨num, dest, output 0 _ rfl 0, output 1 _ rfl 0, output 2 _ rfl 0, output 3 _ rfl 0⟩

#print axioms mixed_test
#print axioms no_moves_test

end CVPRelease.CorrPass
