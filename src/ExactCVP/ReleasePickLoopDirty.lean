import ExactCVP.ReleasePickLoopFixture

/-! # A placed unsorted example with distinct strides and a non-dyadic rank -/

namespace CVPRelease.PickLoop

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open CVP.Parameters (ell)
open PickScan
open ExpLoop (Exact)

variable {m n i j H : ℕ} {a : Fin m → Fraction} {d : Arrays} {p : Fraction}
  {W : Window} {u v : Memory} {xs : Fin m → ℚ} {s : ℚ}

/-- Once an index achieves zero, the strict rule can never move past it. -/
theorem choose_of_first_zero (hn : 0 < n) (hi : i ≤ Pick.count n)
    (pos : 1 ≤ i) (zero : Pick.gap xs s n i = 0)
    (earlier : ∀ j, 1 ≤ j → j < i → 0 < Pick.gap xs s n j) :
    Pick.choose xs s n = i := by
  obtain ⟨lo, _, least⟩ := Pick.choose_min xs s hn
  have eq := (least i pos hi).trans_eq zero
  apply le_antisymm
  · exact le_of_not_gt fun gt => (Nat.not_lt_zero _)
      ((chosen_first xs s n hn i pos gt).trans_eq zero)
  · exact le_of_not_gt fun lt => (not_lt.mpr eq) (earlier _ lo lt)

/-- 2, 3, 0, 2 are stored as 12/6, 21/7, 0/11, 4/2. The lower scan
passes on equality and stops at 3, before the zero. The upper scan
exhausts the view. The next candidate gives two equal cuts. -/
theorem unsorted_cuts :
    ell 3 = 3 ∧ Pick.N 3 = 8 ∧ Pick.count 3 = 27 ∧
    (Pick.lowerCut values varianceValue 3 1).val = 1 ∧
    (Pick.upperCut values varianceValue 3 1).val = 4 ∧
    Pick.gap values varianceValue 3 1 = 3 ∧
    (Pick.lowerCut values varianceValue 3 2).val = 4 ∧
    (Pick.upperCut values varianceValue 3 2).val = 4 ∧
    Pick.gap values varianceValue 3 2 = 0 := by decide

theorem unsorted_choice : Pick.choose values varianceValue 3 = 2 := by
  obtain ⟨_, _, count, _, _, gap, _, _, zero⟩ := unsorted_cuts
  apply choose_of_first_zero (by decide) (by omega) (by decide) zero
  intro j pos lt
  rw [show j = 1 by omega, gap]
  decide

theorem unsorted_words : resultWords values varianceValue 3 = [2,4,4,0,↑(8^48 : ℕ)] := by
  obtain ⟨_, _, _, _, _, _, lo, hi, zero⟩ := unsorted_cuts
  simp only [resultWords, unsorted_choice, lo, hi, zero]
  rfl

/-- A physical host execution from an arbitrary dirty register bank.
The input fixture changes only the eight argument cells and the data.
Both returned cuts and the power refer to candidate two of twenty-seven. -/
theorem dirty_placed {base : ℕ} (high : 256 < base) (dirty : Memory) :
    let d := strided base 5 4
    ∃ u, Source sample d variance 3 u ∧ (∀ r ∈ writes, u r = dirty r) ∧
      ∀ entry : State, entry.mem = u → entry.halted = false →
        ∃ z : State, WordsAt z.mem 50 [2,4,4,0,↑(8^48 : ℕ)] ∧
          Source sample d variance 3 z.mem ∧ z.mem 44 = 3 ∧ z.mem 45 = 27 ∧ z.mem 206 = 8 ∧
          ∀ P, At P entry.pc (fragment ctl (lowered text) entry.pc) →
            Execution (searchWindow sample d variance 3) text writes P entry z
              (fuel values varianceValue 3) (ticks 4 3) (entry.pc+110) ∧
            Budget sample d variance 3 P entry z (fuel values varianceValue 3) (entry.pc+110) ∧
            Timeline P entry sample d variance values varianceValue 3 := by
  intro d
  obtain ⟨u, h, dirtyRegs⟩ := strided_input high (by decide : 0 < 5) sample variance 3 dirty
  refine ⟨u, h, dirtyRegs, fun entry hm live => ?_⟩
  obtain ⟨z, ans, go⟩ := trace (by decide) (strided_apart high 5 4) sample_exact
    variance_exact (entry := entry) (hm.symm ▸ h) live
  obtain ⟨w, dy, log, count, _⟩ := ans.words
  rw [unsorted_words] at w
  exact ⟨z, w, ans.source, log, count, dy, fun P code => go P code _ le_rfl⟩

#print axioms unsorted_choice
#print axioms dirty_placed

end CVPRelease.PickLoop
