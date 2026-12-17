import ExactCVP.ReleaseEmitCastTree

/-!
# Ordered forest and global selection

The child is fixed outside the product over trees. Neither the order nor
the multiplicities of the peel results change before the single selection.
-/

namespace CVPRelease.EmitCast

open GDD.Prob (iidList)
open SpineLaw (Rows depth confidence)
open RecPlan (fair)

variable {p l : ℕ} (B : Spec.Basis p l) (y : Fin p → ℚ) (v target : ℚ) (n : ℕ)
    (child : Rows (l-(Projector.step B v n).cut.val))

/-- Global score and cutoff in physical column coordinates, followed by
the cast to the type returned to the parent. -/
def finish (xs : Rows (15*0+l)) : Rows l :=
  lowerRows (TableRows.select (TableRows.score (widen B) y) (TableRows.margin n target) xs)

theorem finish_eq (xs : Rows (15*0+l)) :
    finish B y target n xs =
      TableRows.select (TableRows.score B y) (TableRows.margin n target) (lowerRows xs) :=
  select_cast (rank l) B y _ xs

theorem finish_words (xs : Rows (15*0+l)) :
    ForestArgs.rowWords (finish B y target n xs) =
      ForestArgs.rowWords
        (TableRows.select (TableRows.score (widen B) y) (TableRows.margin n target) xs) :=
  lower_words _

/-- Raw rows in order, for arbitrary numbers of repetitions, before
the global minimum and the last-occurrence filter. -/
theorem raw (j w R : ℕ) :
    let r := prepared B y v n child
    let a := mark B y v n child
    (iidList (SplitPaths.tree j l w r.read) R).map (lowerRows ∘ List.flatten) =
      (CVP.Poisson.uniform (TableRows.Tape l j w a.bits R)).map
        (TableRows.raw (TableRows.standardOrder l) j w R a.sample) := by
  dsimp only
  rw [ProjectForest.raw, ← history B y v n child, PMF.map_comp]
  exact congrArg (fun f => PMF.map f _) (funext lower_flatten)

/-- Exact typed equality at any confidence, without hypotheses on the
basis, signs of squared scales, choice of child or any of the ranks. -/
theorem emit (q : ℕ) :
    let j := 24 * Regime.logarithm n * (Projector.step B v n).index - 1
    let w := Regime.pad n
    let R := Cover.repetitions l w q
    let r := prepared B y v n child
    (iidList (SplitPaths.tree j l w r.read) R).map
        (fun trees => TableRows.select (TableRows.score B y) (TableRows.margin n target)
          (lowerRows trees.flatten)) =
      RecPlan.emit fair B y v target n q child := by
  intro j w R r
  have e := congrArg (PMF.map (TableRows.select (TableRows.score B y)
    (TableRows.margin n target))) (raw B y v n child j w R)
  rw [PMF.map_comp, PMF.map_comp] at e
  exact e

theorem emit_physical (q : ℕ) :
    let j := depth n (Projector.step B v n).index
    let w := Regime.pad n
    let R := Cover.repetitions l w q
    (iidList (SplitPaths.tree j l w (prepared B y v n child).read) R).map
        (fun trees => finish B y target n trees.flatten) =
      RecPlan.emit fair B y v target n q child := by
  simp only [finish_eq]
  exact emit B y v target n child q

/-- The very same history is the raw result of the physical forest
program on the widened basis. Its table cap parameter is the current
projected rank, even when the original rank is different. -/
theorem forest (R : ℕ) :
    Forest.forest (widen B) y v fair n l R (childRows B v n child) =
      (iidList (SplitPaths.tree (depth n (Projector.step B v n).index) l (Regime.pad n)
        (prepared B y v n child).read) R).map List.flatten := by
  rw [← depth_eq]
  exact SplitPaths.after_table (widen B) y v n l R (childRows B v n child)

theorem forest_emit (q : ℕ) :
    let R := Cover.repetitions l (Regime.pad n) q
    (Forest.forest (widen B) y v fair n l R (childRows B v n child)).map
        (finish B y target n) =
      RecPlan.emit fair B y v target n q child := by
  intro R
  rw [forest, PMF.map_comp]
  exact emit_physical B y v target n child q

/-- Public repetitions, with the split-coordinate score made explicit. -/
theorem public_emit :
    let j := 24 * Regime.logarithm n * (Projector.step B v n).index - 1
    let w := Regime.pad n
    let R := Cover.repetitions l w (6 + Regime.logarithm n)
    let r := prepared B y v n child
    (iidList (SplitPaths.tree j l w r.read) R).map
        (fun trees => lowerRows (TableRows.select (TableRows.score (widen B) y)
          (TableRows.margin n target) trees.flatten)) =
      RecPlan.emit fair B y v target n (6 + Regime.logarithm n) child :=
  emit_physical B y v target n child (confidence n)

/-- The nonterminal branch draws the child once, outside the forest. -/
theorem grow (u : ℚ) (move : (Projector.step B v n).variance = some u) (q fuel : ℕ) :
    let z := Projector.step B v n
    let C := Projector.image B z.cut.val
    let t := RationalChart.projectOff B z.cut.val y
    let w := Regime.pad n
    let R := Cover.repetitions (l-z.cut.val) w q
    RecPlan.grow fair n q (fuel+1) B y v =
      (RecPlan.grow fair n q fuel C t u).bind fun xs =>
        (Forest.forest (widen C) t u fair n (l-z.cut.val) R (childRows C u n xs)).map
          (finish C t (Pick.qSq v n z.index) n) := by
  intro z C t w R
  rw [RecPlan.grow, move]
  exact congrArg (PMF.bind (RecPlan.grow fair n q fuel C t u))
    (funext fun xs => (forest_emit C t u (Pick.qSq v n z.index) n xs q).symm)

#print axioms finish
#print axioms finish_eq
#print axioms finish_words
#print axioms raw
#print axioms emit
#print axioms emit_physical
#print axioms forest
#print axioms forest_emit
#print axioms public_emit
#print axioms grow

end CVPRelease.EmitCast
