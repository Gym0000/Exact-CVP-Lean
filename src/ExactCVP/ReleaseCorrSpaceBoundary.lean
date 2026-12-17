import ExactCVP.ReleaseCorrSpaceWitness

/-! # Empty move prefixes, empty root batches and zero dimensions -/

namespace CVPRelease.CorrSpace

open LinftySVP.Algorithm (State Memory Program Instr run)
open LinftySVP.Algorithm.Structured (At)
open Spec (Basis Coeff)

variable {m n : ℕ} {p : Plan} {B : Basis m n} {t : Fin m → ℚ}
    {us roots : List (Coeff n)} {P : Program} {s z : State}

/-- With K zero, N is still one and the move pointer is one-past the gap.
There are no high stores from the start of that gap onward. -/
theorem zero_moves (e : Execution p B t [] roots P s z) :
    run P (45 + 8*(m*n+m)) s = PMF.pure z ∧
    z.mem 103 = ↑(p.base n roots.length + 1 + 10 + n + n) ∧
    z.mem 105 = ↑(p.gap m n 0 roots.length + n) ∧ z.mem 106 = 0 ∧
    z.mem 111 = z.mem 105 ∧
    ∀ j ≤ 45 + 8*(m*n+m), ∀ y ∈ (run P j s).support,
      ∀ i, p.gap m n 0 roots.length ≤ i → y.mem i = s.mem i := by
  have eq : ticks m n ([] : List (Coeff n)).length = 45 + 8*(m*n+m) := by simp [ticks_eq]
  have port := e.output.raw.ports
  rw [← eq]
  refine ⟨e.law, ?_, port.moves, port.number, ?_, ?_⟩
  · simpa [Plan.config, Plan.x, Plan.current] using port.matrix
  · rw [e.output.extra.next, port.moves]
    simp [Plan.config, Plan.stop]
  · intro j hj y hy i lo
    have pr := prefix_protected e hj hy
    rcases lt_or_ge i (p.table m n 0 roots.length) with hi | hi
    · exact pr.zeroRow i lo hi
    · exact pr.tail i (by simpa [Plan.stop] using hi)

/-- R zero leaves both the answer pointer and workspace base at f.
All transfers still execute at their normal lengths. -/
theorem zero_roots (e : Execution p B t us [] P s z) :
    run P (45 + 8*(m*n + m + us.length*n)) s = PMF.pure z ∧
    z.mem 102 = ↑p.free ∧ z.mem 108 = ↑p.roots ∧ z.mem 109 = 0 ∧ z.mem 110 = ↑p.free ∧
    CorrBatch.Buffers p.free p.roots p.free 0 n ∧
    z.mem 111 = ↑(p.table m n us.length 0 + us.length*n) := by
  rw [← ticks_eq]
  refine ⟨e.law, ?_, e.output.extra.input, e.output.extra.count, e.output.extra.output,
    ?_, e.output.extra.next⟩
  · simpa [Plan.config, Plan.base] using e.output.raw.ports.base
  · simpa [Plan.base] using e.output.buffers

/-- At a nonzero PC, all four empty intervals may meet at the minimum
legal input base. The entire high memory, including the tail, survives. -/
theorem empty_test (old : Memory) (cap clock : ℕ) :
    let P := List.replicate 17 (.halt : Instr) ++ spaceProgram 17
    ∃ s z : State, s.pc = 17 ∧ s.time = clock ∧ s.peak = 0 ∧
      run P 45 s = PMF.pure z ∧ z.pc = 83 ∧ z.halted = false ∧
      z.mem 102 = 258 ∧ z.mem 103 = 269 ∧ z.mem 104 = 269 ∧ z.mem 105 = 269 ∧
      z.mem 106 = 0 ∧ z.mem 107 = ↑cap ∧ z.mem 108 = 258 ∧ z.mem 109 = 0 ∧
      z.mem 110 = 258 ∧ z.mem 111 = 269 ∧
      ∀ j ≤ 45, ∀ y ∈ (run P j s).support, ∀ i, 257 ≤ i → y.mem i = old i := by
  intro P
  have place : At P 17 (spaceProgram 17) := Correction.at_pad _ _
  obtain ⟨s, z, pc, time, peak, _, _, fr, e⟩ :=
    dirty_run place (by decide : 258 ≤ 258) cap (0 : Basis 0 0) 0 [] [] old clock 0
  have a := e.output.raw.ports
  have b := e.output.extra
  refine ⟨s, z, pc, time, peak, e.law, by rw [e.pc, pc, size], e.live, a.base, a.matrix,
    a.target, a.moves, a.number, a.budget, b.input, b.count, b.output, b.next, ?_⟩
  intro j hj y hy i hi
  have pr := prefix_protected e hj hy
  have keep : y.mem i = s.mem i := by
    rcases lt_or_ge i 258 with lt | ge
    · exact pr.prior i hi lt
    rcases lt_or_ge i 269 with lt | ge'
    · exact pr.workspace i ge lt
    · exact pr.tail i ge'
  exact keep.trans (fr i (.inr (by omega)) (show i < 258 ∨ 258 ≤ i by omega))

/-- Counts can grow independently of all coordinate extents. The target
is still copied and both count registers are exact. -/
theorem zero_columns_test (K R cap : ℕ) (t : Fin 2 → ℚ) (old : Memory) :
    let P := List.replicate 3 (.halt : Instr) ++ spaceProgram 3
    let Y := ScoreRAM.clearedV (0 : Basis 2 0) t
    ∃ s z : State, s.pc = 3 ∧ s.mem 125 = ↑K ∧ s.mem 128 = ↑R ∧
      run P 61 s = PMF.pure z ∧ z.pc = 69 ∧ z.mem 102 = 260 ∧
      z.mem 103 = ↑(271+K) ∧ z.mem 104 = ↑(271+K) ∧ z.mem 105 = ↑(273+K) ∧
      z.mem 106 = ↑K ∧ z.mem 109 = ↑R ∧ z.mem 110 = 260 ∧ z.mem 111 = ↑(273+K) ∧
      z.mem (271+K) = Y 0 ∧ z.mem (272+K) = Y 1 ∧ z.mem (273+K) = old (273+K) := by
  intro P Y
  have place : At P 3 (spaceProgram 3) := Correction.at_pad _ _
  obtain ⟨s, z, pc, _, _, _, h, fr, e⟩ :=
    dirty_run place (by decide : 258 ≤ 258) cap (0 : Basis 2 0) t
      (List.replicate K 0) (List.replicate R 0) old 0 0
  have a := e.output.raw.ports
  have b := e.output.extra
  have eq : ticks 2 0 (List.replicate K (0 : Coeff 0)).length = 61 := by simp [ticks_eq]
  have tar : Edge.RowAt z.mem (271+K) Y := by
    have data : Edge.RowAt z.mem
        ((dense 258 cap 2 0 K R).y 2 0 K R) Y := by
      have out := e.output.raw.target
      simp only [List.length_replicate] at out
      exact out
    convert data using 1
    simp [dense, Plan.y, Plan.x, Plan.current, Plan.base]
    omega
  have tail := (h.bounds.protected e.frame).tail (273+K)
  refine ⟨s, z, pc, by simpa using h.args.number, by simpa using h.args.count,
    eq ▸ e.law, by rw [e.pc, pc, size], a.base, ?_, ?_, ?_, by simpa using a.number,
    by simpa using b.count, b.output, ?_, tar 0, ?_, ?_⟩
  · rw [a.matrix]
    simp [Plan.config, Plan.x, Plan.current, Plan.base, dense]
    omega
  · rw [a.target]
    simp [Plan.config, Plan.y, Plan.x, Plan.current, Plan.base, dense]
    omega
  · rw [a.moves]
    simp [Plan.config, Plan.table, Plan.gap, Plan.y, Plan.x, Plan.current, Plan.base, dense]
    omega
  · rw [b.next]
    simp [Plan.stop, Plan.table, Plan.gap, Plan.y, Plan.x, Plan.current, Plan.base, dense]
    omega
  · rw [show 272+K = 271+K+1 by omega]
    exact tar 1
  · refine (tail ?_).trans (fr _ (.inr (by omega)) (.inr ?_))
    · simp [Plan.stop, Plan.table, Plan.gap, Plan.y, Plan.x, Plan.current, Plan.base, dense]
      omega
    · simp [dense]
      omega

#print axioms zero_moves
#print axioms zero_roots
#print axioms empty_test
#print axioms zero_columns_test

end CVPRelease.CorrSpace
