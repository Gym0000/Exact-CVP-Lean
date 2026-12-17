import ExactCVP.ReleaseCorrInitPacked

/-! # Empty regions, coincident endpoints, and rejected zero-budget calls -/

namespace CVPRelease.CorrInit

open LinftySVP.Algorithm (Program State Memory run)
open Correction (count)
open CVP.FixedMoves (correct)
open CVP.ResidentFuel (result)

variable {m n N src k : ℕ} {p : Config} {u : Memory} {P : Program} {s v z : State}
  {B : Matrix (Fin m) (Fin n) ℚ} {t : Fin m → ℚ} {c x : Fin n → ℤ} {us : List (Fin n → ℤ)}

open CVP.FixedMoves (index move chosen_spec)

/-- Both empty matrix shapes give ties for every move. The caller accepts
on its first pass even if that consumes the entire positive budget. -/
theorem empty_dimension (r : Invocation p B t c us P s k z)
    (empty : m = 0 ∨ n = 0) (pos : 0 < p.cap) :
    z.mem 3 = 0 ∧ result n (p.cp (count us) n) z.mem = some c ∧
    z.mem (p.desc (count us)+8) = ↑(p.cap-1) := by
  have stop : index B t us c = 0 := by
    apply (chosen_spec B t us c).stop.mpr
    intro y _
    rcases empty with rfl | rfl
    · simp [CVPBase.Distance.squared]
    · rw [show move c y = c from Subsingleton.elim ..]
  obtain ⟨q, eq⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have out : correct B t us p.cap c = (some c, 1) := by rw [eq]; simp [correct, stop]
  exact ⟨by rw [r.call.tag, out]; rfl, by rw [r.call.outcome, out],
    r.call.remaining.trans (by rw [out])⟩

/-- Test at the minimum legal base. The current point, matrix, target,
zero row and move table all begin at 269 and occupy no words. Both dirty
control words and the first old descriptor word are unconstrained. -/
theorem empty_test (old : Memory) (clock : ℕ) :
    let P := List.replicate 37 (.halt : LinftySVP.Algorithm.Instr) ++ initCaller 37
    ∃ s v z : State, ∃ k, s.pc = 37 ∧ s.time = clock ∧ s.peak = 0 ∧
      s.mem 259 = old 259 ∧ s.mem 267 = old 267 ∧ s.mem 268 = old 268 ∧
      run P 94 s = PMF.pure v ∧ v.pc = 81 ∧ v.mem 259 = 0 ∧
      v.mem 265 = 269 ∧ v.mem 266 = 269 ∧ v.mem 267 = old 267 ∧ v.mem 268 = old 268 ∧
      run P (94+k) s = PMF.pure z ∧ z.pc = 213 ∧ z.halted = false ∧
      z.mem 3 = 0 ∧ z.mem 28 = 1 ∧ result 0 269 z.mem = some 0 ∧
      z.mem 257 = old 257 ∧ z.mem 269 = old 269 ∧ z.mem 119 = old 119 := by
  intro P
  let p := packed 258 1 0 0 1
  let B : Matrix (Fin 0) (Fin 0) ℚ := 0
  obtain ⟨a, entry, same⟩ := exists_entry (us := []) (p := p)
    (packed_ordered (by decide) 1 0 0 1) B 0 0 old
  let s : State := ⟨37, a, false, clock, 0⟩
  obtain ⟨v, k, z, call⟩ := init_call (P := P) (s := s) entry rfl (Correction.at_pad _ _)
  have first := init_protected call.front le_rfl (v := v) (by rw [call.front.law]; simp)
  have last := init_retained call le_rfl (y := z) (by rw [call.law]; simp)
  have h := call.front.output.ready.input
  obtain ⟨ok, resultEq, _⟩ := empty_dimension call.second (.inl rfl) (by decide)
  have keep (i : ℕ) (lo : 108 ≤ i) : s.mem i = old i := by
    refine same i (.inr lo) ?_
    change i < 269 ∨ (269 ≤ i ∧ i < 269) ∨ 269 ≤ i
    omega
  exact ⟨s, v, z, k, rfl, rfl, rfl, keep 259 (by decide), keep 267 (by decide),
    keep 268 (by decide), call.front.law, call.front.pc,
    (h.descriptor 0 (by decide)).trans h.source.header.rows,
    (h.descriptor 6 (by decide)).trans h.source.pointAddr,
    (h.descriptor 7 (by decide)).trans h.source.movesAddr,
    (first.reserve 267 (by decide) (by decide)).trans (keep _ (by decide)),
    (first.reserve 268 (by decide) (by decide)).trans (keep _ (by decide)),
    call.law, call.pc, call.second.call.live, ok, call.next.cap, resultEq,
    (last.prior 257 (by decide) (by decide)).trans (keep _ (by decide)),
    (last.moves 269 (by decide)).trans (keep _ (by decide)),
    (last.ports 119 (by decide) (by decide)).trans (keep _ (by decide))⟩

/-- No matrix rows and two columns. The current and prepended zero rows
are adjacent. Both are overwritten, even on an immediate rejection. -/
theorem zero_budget_test (old : Memory) :
    let P := List.replicate 11 (.halt : LinftySVP.Algorithm.Instr) ++ zeroCaller 11
    ∃ s v z : State, ∃ k, s.pc = 11 ∧ s.mem 271 = -3 ∧ s.mem 272 = 7 ∧
      s.mem 273 = old 273 ∧ s.mem 274 = old 274 ∧
      run P 133 s = PMF.pure v ∧ v.pc = 69 ∧
      v.mem 271 = 0 ∧ v.mem 272 = 0 ∧ v.mem 273 = 0 ∧ v.mem 274 = 0 ∧
      run P (133+k) s = PMF.pure z ∧ z.pc = 201 ∧ z.halted = false ∧
      result 2 271 z.mem = none ∧ z.mem 3 = -1 ∧ z.mem 28 = 0 ∧
      z.mem 267 = 0 ∧ z.mem 275 = old 275 := by
  intro P
  let p := packed 258 0 0 2 1
  let B : Matrix (Fin 0) (Fin 2) ℚ := 0
  obtain ⟨a, entry, same⟩ := exists_entry (us := []) (p := p)
    (packed_ordered (by decide) 0 0 2 1) B 0 ![-3, 7] old
  let s : State := ⟨11, a, false, 0, 0⟩
  obtain ⟨v, k, z, call⟩ := zero_call (P := P) (s := s) entry.raw rfl (Correction.at_pad _ _)
  have last := zero_retained call le_rfl (y := z) (by rw [call.law]; simp)
  have h := call.front.output.ready.input.source
  obtain ⟨reject, out, empty, _⟩ := call.second.failure rfl
  exact ⟨s, v, z, k, rfl, entry.data.current 0, entry.data.current 1,
    same 273 (by decide) (by decide), same 274 (by decide) (by decide),
    call.front.law, call.front.pc, h.current 0, h.current 1, h.moves 0 0 rfl 0, h.moves 0 0 rfl 1,
    call.law, call.pc, call.second.call.live, out, reject, call.next.cap, empty,
    (last.moves 275 (by decide)).trans (same _ (by decide) (by decide))⟩

/-- With zero columns and two rows, both repeated moves have length zero.
The target starts exactly at cp. The replacement uses the empty source
at address zero and must leave both target words and all ports alone. -/
theorem no_columns_test (t : Fin 2 → ℚ) (old : Memory) :
    let P := twice 0
    ∃ s v z w y : State, ∃ k d, s.pc = 0 ∧ s.mem 108 = 0 ∧
      run P 94 s = PMF.pure v ∧ v.mem 24 = 271 ∧ v.mem 25 = 273 ∧ v.mem 27 = 3 ∧
      run P (94+k) s = PMF.pure z ∧ z.mem 3 = 0 ∧ result 0 271 z.mem = some 0 ∧
      run P (94+k+7) s = PMF.pure w ∧ w.pc = 190 ∧
      run P (94+k+(7+d)) s = PMF.pure y ∧ y.pc = 322 ∧ y.mem 3 = 0 ∧
      result 0 271 y.mem = some 0 ∧
      ∀ i ≤ 94+k+(7+d), ∀ a ∈ (run P i s).support,
        a.mem 271 = s.mem 271 ∧ a.mem 272 = s.mem 272 ∧
        ∀ j, 100 ≤ j → j < 120 → a.mem j = s.mem j := by
  intro P
  let p := packed 258 1 2 0 3
  let B : Matrix (Fin 2) (Fin 0) ℚ := 0
  let moves : List (Fin 0 → ℤ) := [0, 0]
  obtain ⟨a, h, same⟩ := exists_entry (us := moves) (p := p)
    (packed_ordered (by decide) 1 2 0 3) B t 0 (old.update 108 0)
  let s : State := ⟨0, a, false, 0, 0⟩
  have ptr : a 108 = 0 := (same 108 (by decide) (by decide)).trans (by simp)
  have source : SavedSource p (count moves) 0 (0 : Fin 0 → ℤ) a :=
    ⟨ptr, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  obtain ⟨v, k, z, w, d, y, fst, snd, law, wr, pc, _⟩ :=
    run_twice (P := P) (s := s) h source rfl (LinftySVP.Algorithm.Structured.At.self _)
  obtain ⟨tag, out, _⟩ := empty_dimension fst.second (.inr rfl) (by decide)
  obtain ⟨last, ans, _⟩ := empty_dimension snd.second (.inr rfl) (by decide)
  have regs := fst.front.output.ready.input.source
  refine ⟨s, v, z, w, y, k, d, rfl, ptr, fst.front.law, regs.pointAddr, regs.movesAddr,
    regs.header.length, fst.law, tag, out, (fst.resume _).trans snd.front.law,
    by rw [snd.front.pc, fst.pc]; rfl, law, pc, last, ans, ?_⟩
  intro i hi q hq
  have keep := h.space.retained (wr.frame _ hi q hq)
  exact ⟨keep.target 0, keep.target 1, keep.ports⟩

#print axioms empty_dimension
#print axioms empty_test
#print axioms zero_budget_test
#print axioms no_columns_test

end CVPRelease.CorrInit
