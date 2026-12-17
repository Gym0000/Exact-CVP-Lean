import ExactCVP.ReleaseCorrSpaceSigned

/-! # Independent count boundaries with positive buffer capacities -/

namespace CVPRelease.CorrSpace

open LinftySVP.Algorithm (Memory State Instr run)
open LinftySVP.Algorithm.Structured (At)
open Spec (Basis Coeff)
open RSA.RAM.Lib (WordsAt)

/-- An arbitrary batch can reserve arbitrarily many words in 45 ticks.
With no matrix rows and no moves the code does no indirect access. -/
theorem no_moves_test {n : ℕ} (roots : List (Coeff n)) (old : Memory) :
    let P := List.replicate 8 (.halt : Instr) ++ spaceProgram 8
    let f := 258 + roots.length*n
    let base := f + roots.length*n
    ∃ s z : State, s.pc = 8 ∧ s.mem 125 = 0 ∧ s.mem 128 = ↑roots.length ∧
      run P 45 s = PMF.pure z ∧ z.pc = 74 ∧ z.mem 102 = ↑base ∧ z.mem 106 = 0 ∧
      z.mem 110 = ↑f ∧ z.mem 111 = ↑(base + 11 + n + n + n) ∧
      CorrBatch.Rows z.mem 258 roots ∧
      (∀ a, ¬ Occurs P s 45 a) ∧
      ∀ j ≤ 45, ∀ v ∈ (run P j s).support, ∀ i, f ≤ i → v.mem i = old i := by
  intro P f base
  have place : At P 8 (spaceProgram 8) := Correction.at_pad _ _
  obtain ⟨s, z, pc, _, _, _, h, fr, e⟩ :=
    dirty_run place (by decide : 258 ≤ 258) 0 (0 : Basis 0 n) 0 [] roots old 0 0
  have eq : ticks 0 n ([] : List (Coeff n)).length = 45 := by simp [ticks_eq]
  have high : 258 ≤ f := Nat.le_add_right ..
  have endEq : (dense 258 0 0 n 0 roots.length).free = f := by simp [dense, f]
  rw [← eq]
  refine ⟨s, z, pc, h.args.number, h.args.count, e.law, by rw [e.pc, pc, size],
    ?_, e.output.raw.ports.number, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e.output.raw.ports.base]
    simp [dense, Plan.config, Plan.base, base, f]
  · rw [e.output.extra.output, List.length_nil, endEq]
  · rw [e.output.extra.next]
    simp [Plan.stop, Plan.table, Plan.gap, Plan.y, Plan.x, Plan.current, Plan.base, dense, base, f]
    omega
  · simpa only [dense, Nat.zero_mul, Nat.add_zero, List.length_nil] using e.output.rows
  · intro a
    cases a with
    | read => rw [read_iff h e]; simp
    | write => rw [store_iff e]; simp [Plan.gap, Plan.y, Plan.stop]
  · intro j hj v hv i hi
    have same := e.writes.frame j hj v hv
    refine (same _ ?_).trans (fr _ (.inr (by omega)) (.inr (endEq.le.trans hi)))
    rw [mem_writes]
    simp [Plan.gap, Plan.y, Plan.stop]
    omega

/-- Two nonempty moves, no roots. The first free word is used immediately
as the score base. A dirty two-word zero-row slot and a clean tail coexist. -/
theorem no_roots_test (a b : ℤ) :
    let P := List.replicate 29 (.halt : Instr) ++ spaceProgram 29
    ∃ s z : State, s.pc = 29 ∧ s.mem 125 = 2 ∧ s.mem 128 = 0 ∧ s.mem 129 = 262 ∧
      s.mem 283 = a ∧ s.mem 284 = b ∧ CleanFrom s.mem 289 ∧
      run P 77 s = PMF.pure z ∧ z.pc = 95 ∧ z.mem 102 = 262 ∧ z.mem 110 = 262 ∧
      z.mem 105 = 285 ∧ z.mem 111 = 289 ∧ WordsAt z.mem 285 [-4, 9, 0, -6] ∧
      ∀ j ≤ 77, ∀ v ∈ (run P j s).support, v.mem 283 = a ∧ v.mem 284 = b ∧ CleanFrom v.mem 289 := by
  intro P
  have place : At P 29 (spaceProgram 29) := Correction.at_pad _ _
  let old := ((0 : Memory).update 283 a).update 284 b
  let us : List (Coeff 2) := [![-4,9], ![0,-6]]
  obtain ⟨s, z, pc, _, _, _, h, fr, e⟩ :=
    dirty_run place (by decide : 258 ≤ 258) 8 (0 : Basis 0 2) 0 us [] old 0 0
  have x : s.mem 283 = a := (fr _ (by decide) (by decide)).trans (by
    simp [old, Finsupp.update_apply])
  have y : s.mem 284 = b := (fr _ (by decide) (by decide)).trans (by simp [old])
  have tail : CleanFrom s.mem 289 := by
    intro i hi
    refine (fr i (.inr (by omega)) (.inr (show 262 ≤ i by omega))).trans ?_
    simp [old, Finsupp.update_apply, show i ≠ 283 by omega, show i ≠ 284 by omega]
  have words := e.output.words.2.2.2.2.1
  have list : CorrInit.moveWords us = [-4, 9, 0, -6] := by
    simp [CorrInit.moveWords, us, List.ofFn_succ]
  rw [list] at words
  refine ⟨s, z, pc, h.args.number, h.args.count, h.args.free, x, y, tail, e.law,
    by rw [e.pc, pc, size], e.output.raw.ports.base, e.output.extra.output,
    e.output.raw.ports.moves, e.output.extra.next, words, ?_⟩
  intro j hj v hv
  have pr := prefix_protected e hj hv
  exact ⟨(pr.zeroRow 283 (by decide) (by decide)).trans x,
    (pr.zeroRow 284 (by decide) (by decide)).trans y, pr.cleanFrom le_rfl tail⟩

#print axioms no_moves_test
#print axioms no_roots_test

end CVPRelease.CorrSpace
