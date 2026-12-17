import ExactCVP.ReleaseCorrInitBoundary

/-! # A signed end-to-end regression with a nonintegral basis -/

namespace CVPRelease.CorrInit

open LinftySVP.Algorithm (State Memory run)
open Edge (RowAt)
open CVP.FixedMoves (correct walk)
open CVP.ResidentFuel (result)

open CVP.FixedMoves (index advance move chosen_spec)

private def minusOne : Fin 1 → ℤ := fun _ => -1
private def minusTwo : Fin 1 → ℤ := fun _ => -2
private noncomputable def halfBasis : Matrix (Fin 1) (Fin 1) ℚ := Matrix.of fun _ _ => -1/2

private theorem improve_then_tie :
    index halfBasis 0 [minusOne] minusTwo ≠ 0 ∧
    advance halfBasis 0 [minusOne] minusTwo = 0 ∧
    index halfBasis 0 [minusOne] minusOne = 0 := by
  have ne : index halfBasis 0 [minusOne] minusTwo ≠ 0 := by
    intro stop
    have le := (chosen_spec halfBasis 0 [minusOne] minusTwo).stop.mp stop minusOne (by simp)
    norm_num [CVPBase.Distance.squared, halfBasis, minusOne, minusTwo, move] at le
  have lt := (List.getElem?_eq_some_iff.mp
    (chosen_spec halfBasis 0 [minusOne] minusTwo).found).choose
  simp only [List.length_cons, List.length_nil] at lt
  have idx : index halfBasis 0 [minusOne] minusTwo = 1 := by omega
  refine ⟨ne, ?_, ?_⟩
  · funext i
    norm_num [advance, CVP.FixedMoves.chosen, idx, move, minusOne, minusTwo]
  · apply (chosen_spec halfBasis 0 [minusOne] minusOne).stop.mpr
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · simp
    · norm_num [CVPBase.Distance.squared, halfBasis, minusOne, move]

/-- Start with a dirty reserved row and a signed move. The first call uses
its last pass on an improvement, leaving zero at 314 with the rejection tag.
The next call copies -1 from the earlier buffer at 290, then accepts -1
on a tie. The old descriptor and both control words may contain any integers. -/
theorem signed_reuse_test (dirty fuel spill : ℤ) (time peak : ℕ) :
    let P := List.replicate 13 (.halt : LinftySVP.Algorithm.Instr) ++ twice 13
    ∃ s v z w y : State, ∃ k d,
      s.pc = 13 ∧ s.time = time ∧ s.peak = peak ∧ s.mem 302 = dirty ∧
      s.mem 310 = fuel ∧ s.mem 311 = spill ∧ s.mem 314 = -2 ∧ s.mem 317 = 23 ∧
      run P 102 s = PMF.pure v ∧ v.pc = 57 ∧ v.mem 302 = 1 ∧ v.mem 306 = 312 ∧
      v.mem 308 = 314 ∧ v.mem 309 = 317 ∧ v.mem 317 = 0 ∧ v.mem 318 = -1 ∧
      run P (102+k) s = PMF.pure z ∧ z.pc = 189 ∧ z.mem 3 = -1 ∧
      result 1 314 z.mem = none ∧ z.mem 314 = 0 ∧
      run P (102+k+15) s = PMF.pure w ∧ w.pc = 203 ∧ w.mem 314 = -1 ∧
      run P (102+k+(15+d)) s = PMF.pure y ∧ y.pc = 335 ∧ y.halted = false ∧
      y.mem 3 = 0 ∧ result 1 314 y.mem = some (fun _ => -1) ∧
      y.mem 28 = 1 ∧ y.mem 108 = 290 ∧ y.mem 290 = -1 ∧ y.mem 317 = 0 ∧
      y.mem 318 = -1 ∧ (∀ i < 8, y.mem (302+i) = v.mem (302+i)) := by
  intro P
  let p := packed 300 1 1 1 2
  let old : Memory := (0 : Memory) |>.update 108 290 |>.update 290 (-1) |>.update 302 dirty
    |>.update 310 fuel |>.update 311 spill |>.update 317 23
  obtain ⟨a, h, same⟩ := exists_entry (us := [minusOne]) (p := p)
    (packed_ordered (by decide) 1 1 1 2) halfBasis 0 minusTwo old
  let s : State := ⟨13, a, false, time, peak⟩
  have ptr : a 108 = 290 := (same 108 (by decide) (by decide)).trans (by
    simp [old, Finsupp.update_apply])
  have src : RowAt a 290 minusOne := by
    intro i
    fin_cases i
    exact (same 290 (by decide) (by decide)).trans (by simp [old, Finsupp.update_apply, minusOne])
  have saved := SavedSource.prior (src := 290) ptr src (by decide) (by decide) h.space
  obtain ⟨v, k, z, w, d, y, fst, snd, law, wr, pc, live, reg, _, output, _⟩ :=
    run_twice (P := P) (s := s) h saved rfl (Correction.at_pad _ _)
  have init := fst.front.output.ready.input
  obtain ⟨ne, changePoint, stop⟩ := improve_then_tie
  obtain ⟨tag, none, _, pointEq⟩ := Correction.last_improvement (cap := 0)
    fst.second.call.segments ne
  have change : walk halfBasis 0 [minusOne] minusTwo 1 = 0 := changePoint
  rw [change] at pointEq
  have ok : correct halfBasis 0 [minusOne] p.cap minusOne = (some minusOne, 1) := by
    change correct _ _ _ 1 _ = _
    simp [correct, stop]
  have accept := snd.tag
  rw [ok] at output accept
  have fr := h.space.retained (wr.frame _ le_rfl y (by rw [law]; simp))
  obtain ⟨_, high, desc⟩ := replace_retained snd le_rfl (y := y) (by rw [snd.law]; simp)
  have kept := fst.second.retained le_rfl (v := z) (by rw [fst.second.call.law]; simp)
  refine ⟨s, v, z, w, y, k, d, rfl, rfl, rfl, ?_, ?_, ?_, h.data.current 0, ?_,
    fst.front.law, fst.front.pc,
    (init.descriptor 0 (by decide)).trans init.source.header.rows,
    (init.descriptor 4 (by decide)).trans init.source.header.coeff,
    (init.descriptor 6 (by decide)).trans init.source.pointAddr,
    (init.descriptor 7 (by decide)).trans init.source.movesAddr,
    init.source.moves 0 0 rfl 0, init.source.moves 1 minusOne rfl 0,
    fst.law, fst.pc, tag, none, congrFun pointEq 0,
    (fst.resume _).trans snd.front.law, by rw [snd.front.pc, fst.pc]; rfl,
    snd.front.output.ready.input.source.current 0,
    law, pc, live, by simpa using accept, output, reg,
    (fr.ports 108 (by decide) (by decide)).trans ptr,
    (fr.prior 290 (by decide) (by decide)).trans (src 0),
    (high 317 (by decide)).trans ((kept 317 (by decide) (by decide)).trans
      (init.source.moves 0 0 rfl 0)),
    (fr.moves 318 (by decide)).trans (h.data.moves 0 minusOne rfl 0), ?_⟩
  · exact (same 302 (by decide) (by decide)).trans (by simp [old, Finsupp.update_apply])
  · exact (same 310 (by decide) (by decide)).trans (by simp [old, Finsupp.update_apply])
  · exact (same 311 (by decide) (by decide)).trans (by simp [old, Finsupp.update_apply])
  · exact (same 317 (by decide) (by decide)).trans (by simp [old])
  · exact fun i hi => (desc i hi).trans (fst.second.call.descriptor i (by omega))

#print axioms signed_reuse_test

end CVPRelease.CorrInit
