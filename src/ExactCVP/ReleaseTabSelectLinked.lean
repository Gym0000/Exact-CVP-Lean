import ExactCVP.ReleaseTabSelectPeak
import ExactCVP.ReleaseTabSelectExamples

/-! Embedding the signed example between arbitrary caller fragments. -/

namespace CVPRelease.TabSelect

open LinftySVP.Algorithm (Memory Program State run addressBits bits bits_mul_bound)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (Fits FitsTable TableAt RowAt)
open TableRows (distinct select score margin)

theorem program_at (front back : Program) :
    At (front ++ (program front.length ++ back)) front.length (program front.length) := by
  simpa only [Nat.zero_add] using
    (At.self (front ++ (program front.length ++ back))).right.left

namespace Test

/-- The third result points to dense row 2, whose physical occurrence
index is 3. Slot 0 contained the other copy of the very same vector. -/
theorem last_duplicate {v : Memory} (origins : Origins B xs zs v) :
    v 276 = 2 ∧ v 284 = 3 := by
  let j : Fin zs.length := ⟨2, by decide⟩
  let r : Fin (distinct xs).length := ⟨2, by decide +kernel⟩
  let l : Fin xs.length := ⟨3, by decide⟩
  obtain ⟨a, i, rank, pos, dense, raw, last, _⟩ := origins j
  have atRank : (distinct xs).get r = zs.get j := by
    funext x
    fin_cases x
    decide +kernel
  have same : a = r := List.nodup_iff_injective_get.mp
    (TableRows.distinct_nodup xs) (dense.trans atRank.symm)
  subst a
  have lower : 3 ≤ i.val := last l rfl
  have le : ∀ q : Fin xs.length, xs.get q 0 = -2 → q.val ≤ 3 := by decide +kernel
  have upper := le i (congrFun raw 0)
  have id : i.val = 3 := le_antisymm upper lower
  rw [id] at pos
  exact ⟨rank, pos⟩

/-- Actual external placement, including an arbitrary start clock and
peak. The caller may fill any unused cell with a word of any size. -/
theorem relocated (m : Memory) (front back : Program) (clock peak : ℕ) :
    let P := front ++ (program front.length ++ back)
    let a : State := ⟨front.length, install m, false, clock, peak⟩
    ∃ z j, run P j a = PMF.pure z ∧ z.pc = front.length+441 ∧ z.halted = false ∧
      j ≤ 3810 ∧ DenomRAM.Billed P a z j ∧ z.time ≤ clock + timeBound 258 front.length 2 1 8 5 ∧
      SpaceTrace P a j 258 2 1 8 5 7 5 ∧
      z.mem 41 = 5 ∧ TrimRAM.readRows 1 z.mem = zs ∧ WordsAt z.mem 298 [-1,2,-2,0,1] ∧
      z.mem 276 = 2 ∧ z.mem 284 = 3 := by
  intro P a
  have h : Input (adjacent 258 2 1 xs.length) c X y xs a.mem := input m
  have atPC : At P a.pc (program a.pc) := program_at front back
  obtain ⟨z, j, path, actual, pc, done, origins, _, _⟩ :=
    adjacent_placed (xs := xs) (base := 258) (a := a) (by decide) h representation rfl atPC
  obtain ⟨bill, used⟩ := resource_trace (base := 258) (xs := xs) (a := a) (z := z)
    (by decide) h representation rfl atPC actual path.path path.live
  obtain ⟨w, b, k, budget, _, _⟩ := sample_cost
  have steps := path.bound
  rw [b, k] at steps
  have price := path.limits.2
  rw [w] at price
  rw [w, k, as_rows] at used
  rw [as_rows] at origins
  exact ⟨z, j, path.path, pc, path.live, steps.trans budget.le, bill, price, used,
    done.length.trans (by rw [as_rows]; rfl), done.read.trans as_rows,
    sample_words done, last_duplicate origins⟩

#print axioms program_at
#print axioms last_duplicate
#print axioms relocated

end Test
end CVPRelease.TabSelect
