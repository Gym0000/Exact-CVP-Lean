import ExactCVP.ReleaseNextNormUniform

/-! # Nonzero placement, dirty outputs, and two different terminal cuts -/

namespace CVPRelease.NextNorm

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPBase (gsLengthSq)
open GramCore (Data Column)
open GramRebase (cache)
open Spec (Basis)
open LevelReuse (Cache)
open PickScan (Fraction pivots)
open WindowStep (cut Input Room window allowance)
open WarmTargets (PairAt)
open ExpLoop (Exact)
open FasterSVP.GDD26.Lib.Binary (gcdIterations gcdIterations_le_size)

open WindowStep (testC testData testA test_rep test_full test_lengths dirty_input)
open PickScan (power)

variable {h : ℕ} {p : Fraction} {s : ℚ}

def testHost (after : Program) := host (List.replicate 7 .halt) after

/-- Only the five arguments and the scaled cache are installed. Every
potentially writable register keeps its arbitrary old value at entry. -/
theorem fixture (dirty : Memory) (after : Program) (hh : h ≤ 2) (hs : 0 < s)
    (val : (p.num : ℚ) / p.den = s) :
    ∃ entry z : State, entry.pc = 7 ∧ entry.halted = false ∧ Input 257 h testC p entry.mem ∧
      (∀ r ∈ writes, entry.mem r = dirty r) ∧
      Placed 257 h testC p (Pick.suffixData testData h) s (testHost after) entry z 198 := by
  obtain ⟨u, x, keep⟩ := dirty_input (C := testC) dirty (by decide : 257 ≤ 257)
    (by decide) h p
  let entry : State := { LinftySVP.Algorithm.init u with pc := 7 }
  obtain ⟨z, _, go⟩ := placed (entry := entry) test_rep test_full (by decide) (by decide)
    hh hs val x rfl
  refine ⟨entry, z, rfl, rfl, x, keep, ?_⟩
  rw [← test_lengths]
  exact go _ (host_at (List.replicate 7 .halt) after) 198 le_rfl

/-- The branch is executed at 161. The next PC is 198, and the only
memory operand between those states is the stop bit. -/
theorem stop_fixture (dirty : Memory) (after : Program) (hh : h ≤ 2) (hs : 0 < s)
    (val : (p.num : ℚ) / p.den = s) (hc : cut (Pick.suffixData testData h) s 2 = 2-h)
    {k : ℕ} (count : WindowStep.fuel (Pick.suffixData testData h) s 2 = k) :
    let P := testHost after
    ∃ entry mid z : State, entry.pc = 7 ∧ Input 257 h testC p entry.mem ∧
      run P k entry = PMF.pure mid ∧ mid.pc = 161 ∧ mid.mem 55 = 1 ∧
      P[161]? = some (.jmpPos 55 198) ∧ run P (k+1) entry = PMF.pure z ∧
      z.pc = 198 ∧ z.halted = false ∧ z.mem = mid.mem ∧
      WordsAt z.mem 50 (PickLoop.resultWords (Pick.suffixData testData h) s 2) ∧
      z.mem 55 = 1 ∧ z.mem 56 = dirty 56 ∧ z.mem 57 = dirty 57 ∧
      Untouched P entry (k+1) 56 ∧ Untouched P entry (k+1) 57 := by
  intro P
  obtain ⟨entry, z, site, _, input, keep, paid⟩ := fixture dirty after hh hs val
  obtain ⟨mid, br⟩ := paid.actual
  obtain ⟨steps, flag, num, den, avoid⟩ := paid.stopped hc
  rw [count] at steps
  rw [steps] at avoid
  have pc : mid.pc = 161 := by rw [br.site, site]
  have op := br.fetch
  rw [pc] at op
  exact ⟨entry, mid, z, site, input, count ▸ br.original.execution.span.run, pc,
    (br.stopped hc).1, op, steps ▸ paid.execution.span.run,
    by rw [paid.execution.pc, site, text_size], paid.execution.live, br.reduced.stop hc,
    paid.output.words.1, flag, num.trans (keep 56 (by simp [mem_writes])),
    den.trans (keep 57 (by simp [mem_writes])), avoid⟩

/-- Both columns have already been discarded. The original budget is
still two, and the physical search still visits all eight candidates. -/
theorem empty_suffix (dirty : Memory) (after : Program) :
    let P := testHost after
    ∃ entry mid z : State, entry.pc = 7 ∧ Input 257 2 testC ⟨6,4⟩ entry.mem ∧
      run P 410 entry = PMF.pure mid ∧ mid.pc = 161 ∧ mid.mem 55 = 1 ∧
      P[161]? = some (.jmpPos 55 198) ∧ run P 411 entry = PMF.pure z ∧
      z.pc = 198 ∧ z.halted = false ∧ z.mem = mid.mem ∧
      WordsAt z.mem 50 [1,0,0,0,281474976710656] ∧
      z.mem 55 = 1 ∧ z.mem 56 = dirty 56 ∧ z.mem 57 = dirty 57 ∧
      Untouched P entry 411 56 ∧ Untouched P entry 411 57 := by
  have w : PickLoop.resultWords (Pick.suffixData testData 2) (3/2) 2 =
      [1,0,0,0,281474976710656] := by decide
  rw [← w]
  exact stop_fixture (p := ⟨6,4⟩) dirty after (by decide : 2 ≤ 2)
    (by norm_num : (0 : ℚ) < 3/2) (by norm_num) (by decide) (by decide)

/-- The only remaining column is consumed. The second index wins strictly,
so the same skip is exercised with a nonempty suffix and a nonzero cut. -/
theorem full_cut (dirty : Memory) (after : Program) :
    let P := testHost after
    ∃ entry mid z : State, entry.pc = 7 ∧ Input 257 1 testC ⟨2048,2⟩ entry.mem ∧
      run P 679 entry = PMF.pure mid ∧ mid.pc = 161 ∧ mid.mem 55 = 1 ∧
      P[161]? = some (.jmpPos 55 198) ∧ run P 680 entry = PMF.pure z ∧
      z.pc = 198 ∧ z.halted = false ∧ z.mem = mid.mem ∧
      WordsAt z.mem 50 [2,1,1,0,↑(power 2 2)] ∧
      z.mem 55 = 1 ∧ z.mem 56 = dirty 56 ∧ z.mem 57 = dirty 57 ∧
      Untouched P entry 680 56 ∧ Untouched P entry 680 57 := by
  obtain ⟨_, _, w, hc, count⟩ := WindowStep.nonempty_full_values
  rw [← w]
  exact stop_fixture (p := ⟨2048,2⟩) dirty after (by decide : 1 ≤ 2)
    (by decide : (0 : ℚ) < 1024) (by norm_num) hc count

#print axioms host
#print axioms testHost
#print axioms fixture
#print axioms stop_fixture
#print axioms empty_suffix
#print axioms full_cut

end CVPRelease.NextNorm
