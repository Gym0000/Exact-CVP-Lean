import ExactCVP.ReleaseWarmClearTrial
import ExactCVP.ReleaseWarmClearExample

/-! # A one-bit experiment through both real Gram cache calls -/

namespace CVPRelease.WarmClear

open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun RowAt TableAt)
open Spec (Basis fractions rows)
open ActualTags (queries bitLift)

namespace Boundary
open WarmTargets (packed)
open TapeRAM (Tape image)

def line : Basis 1 1 := Matrix.of ![![1/2]]
def point : Fin 1 → ℚ := ![1/4]

theorem line_rank : LinearIndependent ℚ line.col := by
  apply Matrix.linearIndependent_cols_of_det_ne_zero
  norm_num [line, Matrix.det_fin_one]

theorem line_widths : WarmTargets.Widths 3 line point := by
  constructor
  · intro i j; fin_cases i; fin_cases j; norm_num [WarmTargets.Fits, line]; decide
  · intro i; fin_cases i; norm_num [WarmTargets.Fits, point]; decide

def firstWords (b : Bool) : List ℤ :=
  if b then [1,0,1,1,2] else [16,8,16,1,8]

def secondWords (b : Bool) : List ℤ :=
  if b then [16,-8,16,1,8] else [1,0,1,1,2]

theorem line_queries (w : Tape 1) : queries line point w =
    if w 0 then (![0], ![-1/4]) else (![1/4], ![0]) := by
  rw [ActualTags.queries_eq]
  cases h : w 0 <;> apply Prod.ext <;> funext i <;> fin_cases i <;>
    norm_num [Twice.shifted, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, line, point,
      bitLift, h]

/-- The bit that cancels the first target also turns the second one
negative. The products 8 and 2 exchange sides on that very same bit. -/
theorem coin_words {s : Memory} {w : Tape 1}
    (h : Caches.Complete (packed 258 1 1) 267 line point w s) :
    s 262 = Pilot.B.tag (w 0) ∧ s 267 = (bif w 0 then 1 else 0) ∧
      WordsAt s 288 (firstWords (w 0)) ∧ WordsAt s 293 (secondWords (w 0)) ∧ s 213 = 298 := by
  have left := h.first.flat
  have right := h.second.flat
  rw [line_queries] at left right
  refine ⟨h.input.tape 0, h.shift 0, ?_, ?_, h.next⟩
  · change WordsAt s 288 _ at left
    convert left using 1
    cases w 0 <;> decide +kernel
  · change WordsAt s 293 _ at right
    convert right using 1
    cases w 0 <;> decide +kernel

/-- Construct a physical start over any background without initializing
the tag cell, either normalized answer, either scale, or either cache. -/
theorem line_fixture (old : Memory) :
    ∃ s, WarmTargets.Regs s (packed 258 1 1) 1 1 ∧ WarmTargets.MatrixAt s 258 line ∧
      WarmTargets.ArrayAt s 260 point ∧ s 213 = 267 ∧ ∀ i ≥ 262, s i = old i := by
  obtain ⟨a, regs, fr⟩ := install old 200 [262,1,258,260,263,265,old 206,1]
  obtain ⟨s, data, keep⟩ := install (a.update 213 267) 258 [1,2,1,4]
  have low (i : ℕ) (hi : i < 208) : s i = a i := by
    rw [keep _ (by rw [mem_rg]; omega), Finsupp.update_apply, ite_eq_right (by omega)]
  have input : WordsAt s 258 (fractions (rows line) ++ fractions (List.ofFn point)) := by
    rw [show fractions (rows line) ++ fractions (List.ofFn point) = [1,2,1,4] by decide +kernel]
    exact data
  obtain ⟨mat, tgt⟩ := WarmTargets.words_split.mp input
  rw [raw_length] at tgt
  refine ⟨s, ⟨⟨(low 200 (by decide)).trans (regs 0), (low 201 (by decide)).trans (regs 1)⟩,
    (low 202 (by decide)).trans (regs 2), (low 203 (by decide)).trans (regs 3),
    (low 204 (by decide)).trans (regs 4), (low 205 (by decide)).trans (regs 5),
    (low 207 (by decide)).trans (regs 7)⟩, (WarmTargets.matrix_words ..).mpr mat,
    (WarmTargets.array_words ..).mpr tgt, ?_, ?_⟩
  · rw [keep 213 (by rw [mem_rg]; omega)]; simp
  · intro i hi
    rw [keep _ (by rw [mem_rg]; simp only [List.length_cons, List.length_nil]; omega),
      Finsupp.update_apply, ite_eq_right (by omega),
      fr _ (by rw [mem_rg]; simp only [List.length_cons, List.length_nil]; omega)]

/-- Both outcomes occur in the support of real executions. The returned
joint law and the original list-builder bind are fields of the same trial. -/
theorem coin_run (old : Memory) (rest : Program) :
    let P := image Caches.trialText 0 ++ rest
    ∃ (x : State) (μ : PMF (Flow.Exit (Tape 1))), x.pc = 0 ∧
      (∀ i ≥ 262, x.mem i = old i) ∧
      Caches.Trial P x 267 267 3 (packed 258 1 1) line point μ ∧
      ∀ bit : Bool, ∃ k y, k ≤ Caches.trialTicks 1 1 3 ∧ y ∈ (run P k x).support ∧
        y.pc = 776 ∧ y.halted = false ∧ y.mem 267 = (bif bit then 1 else 0) ∧
        WordsAt y.mem 288 (firstWords bit) ∧ WordsAt y.mem 293 (secondWords bit) ∧
        y.mem 213 = 298 := by
  intro P
  obtain ⟨s, regs, mat, tgt, free, high⟩ := line_fixture old
  let x := LinftySVP.Algorithm.init s
  obtain ⟨μ, trial⟩ := Caches.trial_law (x := x) (f := 267)
    (WarmTargets.packed_layout (p := 258) (by decide) 1 1 3) le_rfl
    (WarmTargets.packed_apart 258 1 1) line_widths regs mat tgt free line_rank rfl (At.self P).left
  refine ⟨x, μ, rfl, high, trial, fun bit => ?_⟩
  let v : Tape 1 := fun _ => bit
  have hv : v ∈ (Draw.fairBits 1).support := by
    rw [← TapeRAM.tapeLaw_fair]; exact TapeRAM.tapeLaw_mem v
  have present : (queries line point v, bitLift v) ∈
      (μ.map fun e => observe e.state.mem 267 1 1).support := by
    rw [trial.joint]
    exact (PMF.mem_support_map_iff ..).mpr ⟨v, hv, rfl⟩
  obtain ⟨e, he, eq⟩ := (PMF.mem_support_map_iff ..).mp present
  obtain ⟨done, pc, live, _, _⟩ := trial.exits e he
  have tag : e.value = v := ActualTags.bitLift_injective
    (congrArg Prod.snd (done.observe_eq.symm.trans eq))
  obtain ⟨_, shift, l, r, stop⟩ := coin_words done
  rw [tag] at shift l r
  exact ⟨e.ticks, e.state, trial.segment.bounded e he, trial.segment.physical e he,
    pc, live, shift, l, r, stop⟩

#print axioms coin_words
#print axioms coin_run

end Boundary
end CVPRelease.WarmClear
