import ExactCVP.ReleaseMixedRadixBoundary

/-! # Concrete checks of order, ties, rectangular scoring and mixed carries -/

namespace CVPRelease.MixedRadix

open Spec
open Tiny (fraction integerQ)

theorem signed_halves :
    roundRatio (-3) 2 = -1 ∧ roundRatio 3 2 = 2 ∧
      roundRatio (-4) 3 = -1 ∧ roundRatio (-5) 3 = -2 := by decide

private def line : Basis 1 1 := fun _ _ => integerQ 1

theorem line_ties :
    let f := fun q => best line (fun _ => q) (Tiny.table line) 0
    f (fraction 1 2) = 0 ∧ f (fraction (-1) 2) = -1 ∧
      f (fraction 2 3) = 1 ∧ f (fraction (-2) 3) = -1 := by decide

private def shear : Basis 3 2 := fun r j =>
  match r.val, j.val with
  | 0,0 | 1,1 => integerQ 1
  | 0,1 => fraction 3 2
  | _,_ => Tiny.zeroQ

private def outside : Fin 3 → ℚ := fun i =>
  match i.val with
  | 0 => fraction 1 2
  | 1 => fraction (-1) 2
  | _ => fraction 1 3

/-- The center for coordinate zero changes with the already written second entry.
The off-span component contributes to the score but cannot alter the minimizer. -/
theorem shear_order :
    let g := Tiny.table shear
    (leaves shear outside g).map List.ofFn =
      [[1,-1],[2,-1],[3,-1],[0,0],[1,0],[2,0],[-2,1],[-1,1],[0,1]] := by decide

theorem unique_record {n : ℕ} (A : Basis m n) (t : Fin m → ℚ) (g : Tiny.Table m n)
    {a : ℕ} (ha : a < Tiny.leafCount n)
    (h : ∀ i : Fin (Tiny.leafCount n),
      score A t (scale A t) (decode A t g i.val) ≤ score A t (scale A t) (decode A t g a) →
        i.val = a) : winner A t g = record A t g (scale A t) a := by
  obtain ⟨hi,hv,hs,hm⟩ := first_min A t g
  have he : (winner A t g).index = a := by
    refine h ⟨_,hi⟩ ?_
    dsimp only
    rw [score_eq, score_eq, CVPBase.Distance.key_le_iff, ← hv]
    exact (hm a ha).1
  change Winner.mk (winner A t g).index (winner A t g).value (winner A t g).vector = _
  rw [hs, hv, he, ← score_eq]
  rfl

theorem shear_score :
    let p := winner shear outside (Tiny.table shear)
    scale shear outside = 24 ∧ p.index = 1 ∧ p.value = 208 ∧ List.ofFn p.vector = [2,-1] := by
  rw [unique_record _ _ _ (a := 1) (by decide)]
  · decide
  · intro i
    change Fin 9 at i
    fin_cases i <;> decide


/-- Run the integer loop on an actual nonzero suffix across two different centers. -/
theorem shear_integer :
    let P := prepare shear outside (Tiny.table shear)
    (integerLoop units P 2 (fun _ => 0) 1 0).2 = 6 ∧
      List.ofFn (integerLoop units P 2 (fun _ => 0) 1 0).1 = [2,-1] ∧
      List.ofFn (integerLoop units P 2 (fun _ => 0) 6 0).1 = [-2,1] ∧
      (integerScore units P (integerLoop units P 2 (fun _ => 0) 1 0).1) = (208,9) := by
  decide

/-- With zero rows the table is singular. The block boundaries and
first and last codes still obey the exact enumeration equations. -/
theorem mixed_carry (A : Basis 0 3) (t : Fin 0 → ℚ) (g : Tiny.Table 0 3) :
    let f := fun u => List.ofFn (decode A t g u)
    Tiny.leafCount 3 = 45 ∧ f 0 = [-1,-1,-2] ∧ f 8 = [1,1,-2] ∧
      f 9 = [-1,-1,-1] ∧ f 44 = [1,1,2] := by
  rw [Subsingleton.elim A (fun _ _ => Tiny.zeroQ), Subsingleton.elim t (fun _ => Tiny.zeroQ),
    Subsingleton.elim g (fun _ _ => Tiny.zeroQ)]
  decide

theorem small_counts :
    Tiny.leafCount 0 = 1 ∧ Tiny.leafCount 1 = 3 ∧ Tiny.leafCount 2 = 9 ∧
    Tiny.leafCount 3 = 45 ∧ Tiny.leafCount 4 = 225 ∧
    scanWork units 0 0 = 1 ∧ scanWork units 1 1 = 17 ∧ scanWork units 3 2 = 152 := by
  decide

#print axioms line
#print axioms shear
#print axioms outside
#print axioms unique_record
#print axioms signed_halves
#print axioms line_ties
#print axioms shear_order
#print axioms shear_score
#print axioms shear_integer
#print axioms mixed_carry
#print axioms small_counts

end CVPRelease.MixedRadix
