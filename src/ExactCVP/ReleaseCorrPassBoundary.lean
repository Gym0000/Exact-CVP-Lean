import ExactCVP.ReleaseCorrPassWitness

/-! # Empty input, absent moves, zero capacity and coincident empty buffers -/

namespace CVPRelease.CorrPass

open LinftySVP.Algorithm (Program State Memory run)
open LinftySVP.Algorithm.Structured (At)
open Spec (Basis Coeff)
open CorrInit (Config packed packed_ordered)
open CorrBatch (Rows Buffers)

variable {m n a q k : ℕ} {p : Config} {P : Program} {B : Basis m n} {t : Fin m → ℚ}
  {us R : List (Coeff n)} {s y v z : State}

namespace Execution

/-- An empty batch still executes preparation. No high word changes
after the adapter, and the prepared point is still physically zero. -/
theorem empty (r : Execution p B t us [] a q P s y v z k) :
    k ≤ 7 ∧ z.time ≤ v.time + 7*(params p B t us [] s.pc).unit ∧
    z.mem 107 = 0 ∧ z.mem 105 = ↑a ∧ z.mem 106 = ↑q ∧ z.mem 28 = ↑p.cap ∧
    Edge.RowAt z.mem (p.cp (Correction.count us) n) (0 : Coeff n) ∧
    ∀ j ≤ k, ∀ w ∈ (run P (prepTicks n+j) s).support, ∀ i, 258 ≤ i → w.mem i = v.mem i := by
  obtain ⟨ticks, cost, num, src, dest, cap, high⟩ := CorrBatch.empty_batch r.batch
  have bounds := r.entry.raw.space.bounds
  refine ⟨ticks, cost, num, src, dest, cap, ?_, ?_⟩
  · exact fun i => (high k le_rfl z r.batch.supported _ (by omega)).trans
      (r.front.output.installed.ready.input.source.current i)
  · intro j le w hw
    rw [r.resume] at hw
    exact high j le w hw

theorem no_moves (r : Execution p B t [] R a q P s y v z k) (pos : 0 < p.cap) :
    z.mem 107 = ↑R.length ∧ z.mem 106 = ↑(q+R.length*n) ∧ Rows z.mem q R := by
  have eq : CleanList.survivors B t [] R p.cap = R := by
    rw [CleanList.survivors_eq]
    apply CorrBatch.all_survive (d := params p B t [] R s.pc)
    intro x _
    change (CVP.FixedMoves.correct B t [] p.cap x).1 = _
    obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [hl, CVP.FixedMoves.correct, ite_eq_left (show CVP.FixedMoves.index B t [] x = 0 from rfl)]
  have h := r.dense
  dsimp only at h
  rw [eq] at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem zero_cap (r : Execution p B t us R a q P s y v z k) (zero : p.cap = 0) :
    z.mem 107 = 0 ∧ z.mem 106 = ↑q ∧ z.mem 28 = 0 ∧
    ∀ j ≤ prepTicks n+k, ∀ w ∈ (run P j s).support, ∀ i, q ≤ i → i < q+R.length*n →
      w.mem i = s.mem i := by
  obtain ⟨num, ptr, cap, _⟩ := r.batch.zero_cap zero
  have eq : CleanList.survivors B t us R p.cap = [] := by
    rw [CleanList.survivors_eq]
    apply CorrBatch.none_survive (d := params p B t us R s.pc)
    intro x _
    change (CVP.FixedMoves.correct B t us p.cap x).1 = none
    rw [zero]
    rfl
  refine ⟨num, ptr, cap, fun j le w hw i lo hi => (r.retained le hw).unused i ?_ hi⟩
  simpa [eq] using lo

end Execution

/-- Two columns, zero rows, no moves and no roots. The arbitrary current
and reserved words at 271–274 are overwritten before the batch begins. -/
theorem empty_test (old : Memory) (cap clock : ℕ) :
    let P := List.replicate 37 (.halt : LinftySVP.Algorithm.Instr) ++ program 37
    ∃ s y v z : State, ∃ k ≤ 7, s.pc = 37 ∧ s.time = clock ∧ s.peak = 0 ∧
      s.mem 11 = old 11 ∧ s.mem 256 = old 256 ∧ s.mem 271 = old 271 ∧ s.mem 274 = old 274 ∧
      run P 133 s = PMF.pure y ∧ y.pc = 95 ∧ y.mem 11 = 0 ∧ y.mem 271 = 0 ∧ y.mem 272 = 0 ∧
      y.mem 273 = 0 ∧ y.mem 274 = 0 ∧ run P 136 s = PMF.pure v ∧ v.pc = 98 ∧
      v.mem 100 = 258 ∧ v.mem 101 = 0 ∧ v.mem 102 = 258 ∧
      run P (136+k) s = PMF.pure z ∧ z.pc = 271 ∧ z.halted = false ∧
      z.mem 107 = 0 ∧ z.mem 106 = 258 ∧ z.mem 28 = ↑cap ∧ z.mem 271 = 0 ∧
      z.mem 120 = old 120 ∧ z.mem 255 = old 255 ∧ ∀ i, 275 ≤ i → z.mem i = old i := by
  intro P
  have place : At P 37 (program 37) := Correction.at_pad _ _
  have buf : Buffers 258 258 258 0 2 := ⟨le_rfl, le_rfl, le_rfl, le_rfl, .inl le_rfl⟩
  obtain ⟨s, y, v, z, k, pc, time, peak, same, r⟩ :=
    dirty_pass place (0 : Basis 0 2) 0 [] [] (packed_ordered le_rfl cap 0 2 1) buf old clock 0
  have before (i : ℕ) (bank : i < 100 ∨ 111 ≤ i) : s.mem i = old i := by
    apply same i bank
    · change i < 258 ∨ 258 ≤ i
      omega
    · change i < 273 ∨ (273 ≤ i ∧ i < 275) ∨ 275 ≤ i
      omega
  have point := r.front.first.output.ready.input.source.current
  have reserve := r.front.first.output.ready.input.source.moves 0 0 rfl
  have args := r.front.output.args
  obtain ⟨ticks, _, num, _, cursor, fuel, current, _⟩ := r.empty
  have fr := r.retained le_rfl r.supported
  exact ⟨s, y, v, z, k, ticks, pc, time, peak, before 11 (by decide), before 256 (by decide),
    before 271 (by decide), before 274 (by decide), r.front.first.law,
    by rw [r.front.first.pc, CorrInit.zero_size, pc], r.front.cursor, point 0, point 1,
    reserve 0, reserve 1, r.front.law, by rw [r.front.pc, pc], args.input, args.length, args.output,
    r.law, by rw [r.pc, pc], r.live, num, cursor, fuel, current 0,
    (fr.bank 120 (by decide) (by decide)).trans (before _ (by decide)),
    (fr.bank 255 (by decide) (by decide)).trans (before _ (by decide)),
    fun i hi => (fr.moves i hi).trans (before _ (by omega))⟩

/-- A runtime count independent of the extent. Both pointers are equal
to the score base and there are two real zero-width move records. -/
theorem zero_columns_test (old : Memory) (N cap : ℕ) :
    let P := List.replicate 17 (.halt : LinftySVP.Algorithm.Instr) ++ program 17
    ∃ s z : State, ∃ k, s.pc = 17 ∧ s.mem 109 = ↑N ∧ run P (104+k) s = PMF.pure z ∧
      z.pc = 251 ∧ z.mem 28 = ↑(cap+1) ∧ z.mem 107 = ↑N ∧ z.mem 105 = 258 ∧ z.mem 106 = 258 := by
  intro P
  let R := List.replicate N (0 : Coeff 0)
  have place : At P 17 (program 17) := Correction.at_pad _ _
  have buf : Buffers 258 258 258 R.length 0 :=
    ⟨le_rfl, le_rfl, by simp, by simp, .inl (by simp)⟩
  obtain ⟨s, y, v, z, k, pc, _, _, _, r⟩ :=
    dirty_pass place (0 : Basis 1 0) 0 [0,0] R (packed_ordered le_rfl (cap+1) 1 0 3)
      buf old 0 0
  obtain ⟨num, src, dst, _⟩ := r.batch.zero_dimension rfl (Nat.succ_pos _)
  have len : R.length = N := List.length_replicate
  rw [len] at num
  exact ⟨s, z, k, pc, r.entry.ports.length.trans (congrArg Nat.cast len), r.law,
    by rw [r.pc, pc], r.batch.ready.fuel, num, src, dst⟩

#print axioms Execution.empty
#print axioms Execution.no_moves
#print axioms Execution.zero_cap
#print axioms empty_test
#print axioms zero_columns_test

end CVPRelease.CorrPass
