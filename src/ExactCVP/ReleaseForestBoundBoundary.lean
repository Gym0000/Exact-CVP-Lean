import ExactCVP.ReleaseForestBoundRows
import ExactCVP.ReleaseForestBoundStop

/-!
# Kernel-checked boundaries of the online magnitude bound

Concrete computations use the Boolean-store reader. The inspected count
and the bound with an unread outlier are stated on PairStream itself.
-/

namespace CVPRelease.ForestBound.Boundary

open CVP CVP.PairStream CVP.IntegerAveraging
open RationalChart (Exact.zero)

private def mark (a : ℤ) : Vec 1 := fun _ => a

private def leaf (side : Bool) (path : List Bool) (a : ℤ) : Record 1 (Vec 1) :=
  ⟨(⟨0, Nat.zero_lt_succ 0⟩, side), path.map (fun b => (⟨0, Nat.zero_lt_succ 0⟩, b)), mark a⟩

private def key : ℕ → Vec 1 → Vec 1 := fun _ _ => mark 0

/-- Four bits really are needed for the sum of two three-bit magnitudes.
Both endpoints of the signed magnitude range survive averaging. -/
theorem endpoints :
    PairFits 3 (mark (-7)) (mark (-7)) ∧ PairFits 3 (mark 7) (mark 7) ∧
      ((-7 : ℤ) + (-7)).natAbs.size = 4 ∧
      midpoint (mark (-7)) (mark (-7)) 0 = -7 ∧ midpoint (mark 7) (mark 7) 0 = 7 := by
  have lo : Fits 3 (mark (-7)) := fun _ => by unfold mark; decide
  have hi : Fits 3 (mark 7) := fun _ => by unfold mark; decide
  exact ⟨pairFits lo lo, pairFits hi hi, by decide +kernel⟩

/-- Two copies of -7 and a third left partner await one right arrival.
The last input is deliberately outside the three-bit bound. -/
private def burst : Cover.Batch 1 1 :=
  [leaf false [] (-7), leaf false [] (-7), leaf false [] 5, leaf true [] (-7),
   leaf true [] 101]

theorem cut_order :
    let out := fun T C => (Front.loop (IntegerTree.rules key) T C initial burst).map List.ofFn
    out 0 5 = [] ∧ out 5 0 = [] ∧ out 3 5 = [] ∧
      out 5 2 = [[-7], [-7]] ∧ out 4 5 = [[-7], [-7], [-1]] ∧
      out 5 4 = [[-7], [-7], [-1], [47]] := by
  decide +kernel

/-- Clipping the final burst after two partners still stores the triggering
right occurrence and all three old partners. The outlier never enters. -/
theorem last_insertion :
    let R := IntegerTree.rules key
    let p := stopped R 5 2 initial burst
    let b := p.2.buckets (0, mark 1)
    p.1.1 = 4 ∧ p.1.2.length = 2 ∧
      b.left.map List.ofFn = [[-7], [-7], [5]] ∧ b.right.map List.ofFn = [[-7]] ∧
      (stopped R 5 0 initial burst).1.1 = 0 ∧ (stopped R 0 2 initial burst).1.1 = 0 := by
  decide +kernel

theorem inspected_count : (limited (IntegerTree.rules key) 5 2 initial burst).1 = 4 := by
  have test (i : ℕ) := consumed_iff (IntegerTree.rules key) 5 2 initial burst i
  have lo : 3 < (limited (IntegerTree.rules key) 5 2 initial burst).1 := by
    rw [test, ← Front.advance_eq]
    decide +kernel
  have hi : ¬4 < (limited (IntegerTree.rules key) 5 2 initial burst).1 := by
    rw [test, ← Front.advance_eq]
    decide +kernel
  omega

/-- This example would fail with a hypothesis on the whole input batch. -/
theorem unread_outlier :
    ¬ BatchFits 3 burst ∧ LimitedFits 3 (IntegerTree.rules key) 5 2 initial burst ∧
      (PairStream.capped (IntegerTree.rules key) 5 2 burst).map List.ofFn = [[-7], [-7]] := by
  refine ⟨?_, limited_fits key 5 2 live_initial ?_, ?_⟩
  · intro h
    have bad := h (leaf true [] 101) (by simp [burst]) 0
    exact (by decide : ¬(101 : ℤ).natAbs < Nat.pow 2 3) bad
  · rw [inspected_count]
    intro a ha
    simp [burst] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> intro i <;> simp only [leaf, mark] <;> decide +kernel
  · unfold PairStream.capped
    rw [← Front.loop_eq]
    exact cut_order.2.2.2.1

/-- The first right arrival pairs with a later left arrival. The odd sum
-13 divides to -7, which is stored one level up. A shorter route then
meets it, and the result pairs with a direct root arrival. -/
theorem ragged_waiting :
    let R := IntegerTree.rules key
    let xs := [leaf false [true, true] (-6), leaf false [false, true] (-7)]
    let u := run (Front.advance R id) initial xs
    let upper : MidKey 1 (Vec 1) := ((0, false), [], 0, mark 0)
    let lower : MidKey 1 (Vec 1) := ((0, false), [(0, true)], 0, mark 0)
    let waiting := match u.1.slots upper with
      | .waitingRight z => some (z 0)
      | _ => none
    let closed := match u.1.slots lower with
      | .closed => true
      | _ => false
    u.2.length = 0 ∧ waiting = some (-7) ∧ closed = true ∧
      (Front.loop R 4 1 initial (xs ++ [leaf false [false] 7, leaf true [] 6])).map
        List.ofFn = [[3]] := by
  decide +kernel

/-- There need not even be a possible digit or coefficient. -/
theorem empty_groups (T C : ℕ) :
    LimitedFits 0 (IntegerTree.rules (n := 0) (fun _ z => z)) T C initial
      ([] : Cover.Batch 0 0) :=
  capped_invariant _ _ _ (fun _ h => False.elim (List.not_mem_nil h))

private def tape {a : ℕ} (ones : List ℕ) : Front.Bits a := fun i => ones.contains i.val

/-- The bound at W = 0 permits zero, also on a nonempty output with B = 0. -/
theorem zero_width :
    let sample : Front.Sampler 0 1 1 0 := fun _ _ => mark 0
    let zs := Front.matrixRoots (d := 0) (m := 1) (TableRows.standardOrder 1)
      0 1 0 1 sample (tape [2])
    zs.map List.ofFn = [[0]] ∧ ∀ z ∈ zs, Fits 0 z := by
  refine ⟨by decide +kernel, ?_⟩
  exact matrixRoots (d := 0) (m := 1) (B := 0) (sample := fun _ _ => mark 0)
    (TableRows.standardOrder 1) 0 1 0 1 (fun _ _ _ => by change (0 : ℤ).natAbs < Nat.pow 2 0; decide) (tape [2])

private def sampleBit (x : Front.Bits 1) : Vec 1 := mark (bif x ⟨0, Nat.zero_lt_succ 0⟩ then 7 else -7)

/-- At the actual repetition count two trees emit -7 and the others
emit nothing. Deduplication leaves exactly one row. An all-left tape
gives the empty table under the very same parameters. -/
theorem projected_tapes :
    let A : Matrix (Fin 0) (Fin 1) ℚ := Fin.elim0
    let read := TableRows.buildAt A Fin.elim0 Exact.zero 0 0 0 0 sampleBit
    Cover.repetitions 1 0 0 = 32 ∧
      (TableRows.raw (TableRows.standardOrder 1) 0 0 32 sampleBit (tape [3, 11])).map
        List.ofFn = [[-7], [-7]] ∧
      (read (tape [3, 11])).map List.ofFn = [[-7]] ∧ (read (tape [])).length = 0 := by
  decide +kernel

#print axioms mark
#print axioms leaf
#print axioms key
#print axioms burst
#print axioms tape
#print axioms sampleBit
#print axioms endpoints
#print axioms cut_order
#print axioms last_insertion
#print axioms inspected_count
#print axioms unread_outlier
#print axioms ragged_waiting
#print axioms empty_groups
#print axioms zero_width
#print axioms projected_tapes

end CVPRelease.ForestBound.Boundary
