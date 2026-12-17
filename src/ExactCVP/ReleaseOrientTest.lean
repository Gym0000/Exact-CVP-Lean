import ExactCVP.ReleaseBudgetGate
import ExactCVP.ReleaseOrientProgram
import ExactCVP.ReleaseOrientTestCaller
import ExactCVP.ReleaseOrientTestExact

/-!
# Paid orientation decision at the entry of the two-list search

* `program` is a fixed 22-instruction returning fragment. Cells 200–204
  contain the rank, h, positive q and the two original row counts.
* `program_run` and `run_any_size` are Compose.Runs contracts. The latter
  computes a sufficient window from the inputs alone. The bit in 210 selects
  sparse on equality, 211 is the unscaled cutoff, and 212 is the meter limit.
* `program_correct` chooses a common memory and instruction count for every
  placement. `program_placed` supplies a `Returned` certificate at a given PC.
  `dispatch_placed` also charges a following caller jump on cell 210.
* `program_exact`, `exact_run` and `exact_placed` give the branch-sensitive
  count of five steps per doubling plus 17 on sparse or 15 on dense.
* `tight_run` and `Footprint` restrict writes to the five scratch cells
  20–23 and 27, the three outputs, and control cell 256. No instruction
  accesses cells 201, 205 or 206, even temporarily.
* `search_entry` connects the very same physical result to `Orient.program`
  for all tapes and interpreters. This module stops before either search.
-/

namespace CVPRelease.OrientTest

open CVP.Parameters (Schedule hot)
open RSA.RAM.Lib (WordsAt cw)
open LinftySVP.Algorithm.Structured (At fragment)
open LinftySVP.Layered.Main (ctl lowered)

/-- The concrete machine image to insert at the caller's entry PC. -/
def codeAt (pc : ℕ) : LinftySVP.Algorithm.Program :=
  fragment ctl (lowered program) pc

theorem codeAt_length (pc : ℕ) : (codeAt pc).length = 22 := by
  simp [codeAt, program_size]

variable {c : Schedule} {p n : ℕ} {xs ys : List (Spec.Coeff n)}
    {m y : LinftySVP.Algorithm.Memory}

/-- The sign test used by a physical jump selects exactly the original
monadic branch. The dense calls retain their order and target positions. -/
theorem Output.handoff (out : Output c n xs.length ys.length m y)
    {M : Type → Type} [Monad M] (B : Spec.Basis p n) (t : Fin p → ℚ)
    (w : Fin n → Bool) (bits : ∀ l, M (Fin l → Bool)) (draw : DenseCoeff.Interpreter n M) :
    Orient.program c B t w xs ys bits draw =
      (if 0 < y 210 then
        pure (CleanList.choose B t (Orient.pairSums (ActualTags.bitLift w) xs ys))
      else do
        let a ← DenseCoeff.runWith c B t t 0 (ActualTags.bitLift w) xs ys bits draw
        let b ← DenseCoeff.runWith c B t 0 t (ActualTags.bitLift w) ys xs bits draw
        pure (Orient.combine B t a b)) := by
  by_cases h : 0 < y 210
  · rw [ite_eq_left h]
    exact Orient.program_sparse B t c w bits draw (out.positive.mp h)
  · rw [ite_eq_right h]
    exact Orient.program_dense B t c w bits draw (lt_of_not_ge (mt out.positive.mpr h))

/-- Original coefficient buffers may alias. In particular zero-dimensional
rows require no data cells and their counts still participate in the test. -/
theorem Output.rows (out : Output c n xs.length ys.length m y) {a b : ℕ}
    (left : 256 < a) (right : 256 < b)
    (x : WordsAt m a (cw xs)) (z : WordsAt m b (cw ys)) :
    WordsAt y a (cw xs) ∧ WordsAt y b (cw ys) :=
  ⟨out.array left x, out.array right z⟩

/-- The machine path is chosen before the caller supplies a basis, target,
tag, monad or source of randomness. Arrays have no role in the precondition.
Every prefix preserves the caller outside the reserved writes, as expressed
by `Footprint.frame_at`. -/
theorem search_entry {P : LinftySVP.Algorithm.Program} {s : LinftySVP.Algorithm.State}
    (i : AtInput c n xs.length ys.length s.mem) (live : s.halted = false)
    (placed : At P s.pc (fragment ctl (lowered program) s.pc)) :
    ∃ (k : ℕ) (z : LinftySVP.Algorithm.State),
      k = exactTicks c n xs.length ys.length ∧
      Returned c n xs.length ys.length P s z k ∧ Footprint P s z k ∧
      LinftySVP.Algorithm.run P k s = PMF.pure z ∧
      (z.mem 210 = 1 ↔ xs.length * ys.length * 2 ^ hot c n ≤ 2 ^ n) ∧
      (z.mem 210 = 0 ↔ 2 ^ n < xs.length * ys.length * 2 ^ hot c n) ∧
      z.mem 211 = ((2 ^ (n - hot c n) : ℕ) : ℤ) ∧ z.mem 212 = (Meter.limit c n : ℤ) ∧
      (∀ a b : ℕ, 256 < a → 256 < b →
        WordsAt s.mem a (cw xs) → WordsAt s.mem b (cw ys) →
        WordsAt z.mem a (cw xs) ∧ WordsAt z.mem b (cw ys)) ∧
      ∀ {M : Type → Type} [Monad M] {d : ℕ} (B : Spec.Basis d n) (t : Fin d → ℚ)
        (w : Fin n → Bool) (bits : ∀ l, M (Fin l → Bool)) (draw : DenseCoeff.Interpreter n M),
        Orient.program c B t w xs ys bits draw =
          (if 0 < z.mem 210 then
            pure (CleanList.choose B t (Orient.pairSums (ActualTags.bitLift w) xs ys))
          else do
            let a ← DenseCoeff.runWith c B t t 0 (ActualTags.bitLift w) xs ys bits draw
            let b ← DenseCoeff.runWith c B t 0 t (ActualTags.bitLift w) ys xs bits draw
            pure (Orient.combine B t a b)) := by
  obtain ⟨z, ret, frame, path⟩ := exact_placed i live placed
  have out := ret.output
  refine ⟨_, z, rfl, ret, frame, path, out.sparse, out.dense, out.power, out.limit,
    fun _ _ => out.rows (xs := xs) (ys := ys), ?_⟩
  intro M inst d B t w bits draw
  exact out.handoff B t w bits draw

#print axioms compareOps
#print axioms program
#print axioms codeAt
#print axioms codeAt_length
#print axioms program_clean
#print axioms program_size
#print axioms program_run
#print axioms run_any_size
#print axioms tight_run
#print axioms program_exact
#print axioms exact_run
#print axioms exact_placed
#print axioms Footprint.no_extra
#print axioms program_correct
#print axioms program_placed
#print axioms dispatch_placed
#print axioms Output.handoff
#print axioms Output.rows
#print axioms search_entry
#print axioms tie_run
#print axioms one_over_run
#print axioms empty_run
#print axioms Tests.huge_tie
#print axioms Tests.huge_product
#print axioms Tests.placed_tie
#print axioms Tests.placed_dense
#print axioms Tests.placed_empty

end CVPRelease.OrientTest
