import ExactCVP.ReleaseTableRowsConsumer
import ExactCVP.ReleaseTableRowsEmpty

/-!
# Kernel-checked boundaries and concrete routed tapes

The tests evaluate the actual constructors, using integer coordinate lists
to inspect their output. No equality procedure on functions is executed.
-/

namespace CVPRelease.TableRows

open CVP.IntegerAveraging RationalChart

namespace Boundary

private def coeff (z : ℤ) : Vec 1 := fun _ => z

private def halfColumn : Matrix (Fin 2) (Fin 1) ℚ :=
  fun i _ => if i.val = 0 then ⟨1, 2, by decide, by decide⟩ else Exact.zero

private def offSpan (i : Fin 2) : ℚ :=
  if i.val = 0 then Exact.zero else ⟨3, 2, by decide, by decide⟩

private def eighth : ℚ := ⟨1, 8, by decide, by decide⟩

/-- The score is 9/4 + z²/4. With original rank two the margin is one.
Both endpoints survive, even though they have the same parity as zero.
The earlier occurrence of -2 is removed, and ±3 are out of the window. -/
theorem rectangular_closed :
    let s := score halfColumn offSpan
    let xs := [-2, -1, 2, -2, 3, 0, 1, -3].map coeff
    minimum s xs = some (⟨9, 4, by decide, by decide⟩ : ℚ) ∧
      margin 2 eighth = 1 ∧
      (select s (margin 2 eighth) xs).map List.ofFn = [[-1], [2], [-2], [0], [1]] := by
  decide +kernel

/-- Zero tolerance with the closest point absent retains both least observed
rows, although their score is strictly above the true minimum. -/
theorem missed_minimum :
    let s := score halfColumn offSpan
    let xs := [3, 2, -2, -3, -2].map coeff
    minimum s xs = some (⟨13, 4, by decide, by decide⟩ : ℚ) ∧
      (select s (margin 0 eighth) xs).map List.ofFn = [[2], [-2]] := by
  decide +kernel

/-- At rank zero the only tuple has no coordinates. Repeats collapse to
one row, whereas no observations give no rows. -/
theorem rank_zero :
    let A : Matrix (Fin 0) (Fin 0) ℚ := fun i => Fin.elim0 i
    let s := score A Fin.elim0
    let z : Vec 0 := Fin.elim0
    s z = 0 ∧ minimum s [] = none ∧
      (select s eighth [z, z]).map List.ofFn = [[]] ∧
      (build A Fin.elim0 eighth 0 0 0 1 (B := 0) (fun _ => z) (fun _ => true)).length = 0 := by
  decide +kernel

private def unitColumn : Matrix (Fin 1) (Fin 1) ℚ := fun _ _ => Exact.integer 1
private def mark (x : Front.Bits 1) : Vec 1 := coeff (bif x ⟨0, Nat.zero_lt_succ 0⟩ then 2 else 0)

private def tape {a : ℕ} (ones : List ℕ) : Front.Bits a :=
  fun i => ones.contains i.val

/-- Two actual records, each with a payload bit, two group bits and a side
bit. Opposite sides in one group emit the midpoint. Changing just the group
bit or just the side bit prevents that emission. -/
theorem root_digits :
    let f := build unitColumn (fun _ => Exact.zero) eighth 1 0 0 1 mark
    tapeBits 1 0 0 1 1 = 8 ∧
      (f (tape [0, 3])).map List.ofFn = [[1]] ∧
      (f (tape [0, 1, 3])).length = 0 ∧
      (f (tape [0])).length = 0 := by
  decide +kernel

/-- Two separately stopped trees yield 0 and 2. A common minimum removes
the latter at target zero and keeps both at target one. Identical trees
emit two copies before the global deduplication step. -/
theorem two_trees :
    let f := fun t => build unitColumn (fun _ => Exact.integer t) eighth 1 0 0 2 mark
    let x : Tape 1 0 0 1 2 := tape [0, 3, 4, 11]
    let y : Tape 1 0 0 1 2 := tape [3, 11]
    (raw (standardOrder 1) 0 0 2 mark x).map List.ofFn = [[0], [2]] ∧
      (f 0 x).map List.ofFn = [[0]] ∧
      (f 1 x).map List.ofFn = [[0], [2]] ∧
      (raw (standardOrder 1) 0 0 2 mark y).map List.ofFn = [[0], [0]] ∧
      (f 0 y).map List.ofFn = [[0]] := by
  decide +kernel

/-- With zero payload bits, four records still consume forty routing bits
at depth one. The two middle pairs meet at the root. Removing a single
inner side bit prevents one pair and leaves the output empty. -/
theorem inner_digit :
    let A : Matrix (Fin 2) (Fin 2) ℚ :=
      fun i j => if i.val = j.val then Exact.integer 1 else Exact.zero
    let f := build A (fun _ => Exact.zero) eighth 2 1 0 1 (B := 0) (fun _ _ => -1)
    tapeBits 2 1 0 0 1 = 40 ∧
      (f (tape [14, 29, 34, 39])).map List.ofFn = [[-1, -1]] ∧
      (f (tape [29, 34, 39])).length = 0 := by
  decide +kernel

/-- Three left records followed by five right records in the same root
bucket can form fifteen pairs. The cap cuts the third burst after two
of its three pairs. The eight emissions all represent the same row. -/
theorem burst_cap :
    let A : Matrix (Fin 3) (Fin 3) ℚ :=
      fun i j => if i.val = j.val then Exact.integer 1 else Exact.zero
    let sample : Front.Bits 0 → Vec 3 := fun _ _ => 2
    let x : Tape 3 0 0 0 1 := tape [2, 5, 8, 11, 14]
    (raw (standardOrder 3) 0 0 1 sample x).length = 8 ∧
      (build A (fun _ => Exact.zero) eighth 3 0 0 1 sample x).map List.ofFn = [[2, 2, 2]] := by
  decide +kernel

#print axioms coeff
#print axioms halfColumn
#print axioms offSpan
#print axioms eighth
#print axioms unitColumn
#print axioms mark
#print axioms tape
#print axioms rectangular_closed
#print axioms missed_minimum
#print axioms rank_zero
#print axioms root_digits
#print axioms two_trees
#print axioms inner_digit
#print axioms burst_cap

end Boundary
end CVPRelease.TableRows
